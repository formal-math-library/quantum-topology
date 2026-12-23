import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Linearity
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.Morse
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorseInside
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepMaps.MorsePolynomials

/-!
# The map of a saddle is a chain map that is not null

The map `η` of a saddle exists on every replacement whose two arcs inside exchange their heads.
Any such map anticommutes with the factorizations, by seven identities of polynomials, has quantum
degree `n - 1`, and is not null-homotopic when `n` is positive, as it sends the product of the two
arcs before to their sum after, while the factorizations have no constant term.

## Main results

* `exists_isSaddleMap`, `IsSaddleMap.isChainMap`, `IsSaddleMap.not_isNullHomotopic`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open Outside MvPolynomial

/-- The seven identities say that the map `η` anticommutes with the differentials of the two
pairs of arcs on the four basis vectors. -/
lemma saddle_anticomm {R : Type*} [CommRing R] [Algebra ℚ R] {M : Type*} [AddCommGroup M]
    [Module R M] (n : ℕ) (y : Fin 4 → R) (α : R) (T : M → M)
    (hadd : ∀ u v, T (u + v) = T u + T v) (hT : ∀ (P : R) v, T (P • v) = P • T v)
    {w w₁ w₂ w₁₂ : M}
    (s₀ : T w = arcPolynomial n (y 0) (y 1) • w₁ + arcPolynomial n (y 2) (y 3) • w₂)
    (s₁ : T w₁ = (y 0 - y 1) • w + arcPolynomial n (y 2) (y 3) • w₁₂)
    (s₂ : T w₂ = (y 2 - y 3) • w - arcPolynomial n (y 0) (y 1) • w₁₂)
    (s₁₂ : T w₁₂ = (y 2 - y 3) • w₁ - (y 0 - y 1) • w₂) :
    let e := fun i j k => DiagramMatching.halfTripleSum n (y i) (y j) (y k)
    let u₀ := α • ((e 0 1 2 + e 0 1 3) • w₁ - (e 0 2 3 + e 1 2 3) • w₂)
    let u₁ := -(α • (w + (e 0 1 2 + e 1 2 3) • w₁₂))
    let u₂ := α • (w - (e 0 2 3 + e 0 1 3) • w₁₂)
    let u₁₂ := α • (w₁ + w₂)
    T u₀ + (arcPolynomial n (y 0) (y 3) • u₁ + arcPolynomial n (y 2) (y 1) • u₂) = 0 ∧
      T u₁ + ((y 0 - y 3) • u₀ + arcPolynomial n (y 2) (y 1) • u₁₂) = 0 ∧
      T u₂ + ((y 2 - y 1) • u₀ - arcPolynomial n (y 0) (y 3) • u₁₂) = 0 ∧
      T u₁₂ + ((y 2 - y 1) • u₁ - (y 0 - y 3) • u₂) = 0 := by
  intro e u₀ u₁ u₂ u₁₂
  have hneg : ∀ v, T (-v) = -T v := fun v => by rw [← neg_one_smul R v, hT, neg_one_smul]
  have hsub : ∀ u v, T (u - v) = T u - T v := fun u v => by
    rw [sub_eq_add_neg, hadd, hneg, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [u₀, u₁, u₂, e, hsub, hT, s₁, s₂]
    match_scalars
    · linear_combination α * saddle_identity_none n y
    · linear_combination α * saddle_identity_none_both n y
  · simp only [u₀, u₁, u₁₂, e, hadd, hneg, hT, s₀, s₁₂]
    match_scalars
    · linear_combination α * saddle_identity_first_fst n y
    · linear_combination -α * saddle_identity_first_snd n y
  · simp only [u₀, u₂, u₁₂, e, hsub, hT, s₀, s₁₂]
    match_scalars
    · linear_combination α * saddle_identity_second_fst n y
    · linear_combination -α * saddle_identity_second_snd n y
  · simp only [u₁, u₂, u₁₂, e, hadd, hT, s₁, s₂]
    match_scalars
    · ring
    · linear_combination -α * saddle_identity_both n y

/-- The subsets of a set of two elements. -/
lemma eq_of_subset_pair {α : Type*} [DecidableEq α] {a c : α} {S : Finset α}
    (h : S ⊆ {a, c}) : S = ∅ ∨ S = {a} ∨ S = {c} ∨ S = {a, c} := by
  have hx : ∀ z ∈ S, z = a ∨ z = c := fun z hz => by simpa using h hz
  by_cases ha : a ∈ S <;> by_cases hc : c ∈ S
  · exact .inr (.inr (.inr (Finset.Subset.antisymm h (by simp [Finset.insert_subset_iff, ha, hc]))))
  · exact .inr (.inl (Finset.eq_singleton_iff_unique_mem.2
      ⟨ha, fun z hz => (hx z hz).resolve_right fun e => hc (e ▸ hz)⟩))
  · exact .inr (.inr (.inl (Finset.eq_singleton_iff_unique_mem.2
      ⟨hc, fun z hz => (hx z hz).resolve_left fun e => ha (e ▸ hz)⟩)))
  · exact .inl (Finset.eq_empty_of_forall_notMem fun z hz =>
      (hx z hz).elim (fun e => ha (e ▸ hz)) fun e => hc (e ▸ hz))

namespace LinkMarking

variable {D : LinkDiagram} (μ : LinkMarking D) (n : ℕ)

/-- The terms of two arcs on the chains of these arcs. -/
lemma twoTerms_apply {i j : Fin μ.arcs.length} (hij : i ≠ j) :
    let T := μ.rowTerm n (Fin.natAdd _ i) + μ.rowTerm n (Fin.natAdd _ j)
    let a := fun k : Fin μ.arcs.length => arcPolynomial n (μ.arcs.get k).1 (μ.arcs.get k).2
    let b := fun k : Fin μ.arcs.length => (μ.arcs.get k).1 - (μ.arcs.get k).2
    let w := μ.baseChain
    T w = a i • μ.addArc i w + a j • μ.addArc j w ∧
      T (μ.addArc i w) = b i • w + a j • μ.addArc j (μ.addArc i w) ∧
      T (μ.addArc j w) = b j • w - a i • μ.addArc j (μ.addArc i w) ∧
      T (μ.addArc j (μ.addArc i w)) = b j • μ.addArc i w - b i • μ.addArc j w := by
  intro T a b w
  have hT : ∀ v, T v = (a i • μ.addArc i v + b i • μ.rowDown (Fin.natAdd _ i) v) +
      (a j • μ.addArc j v + b j • μ.rowDown (Fin.natAdd _ j) v) := fun v => by
    rw [LinearMap.add_apply, rowTerm_arc_apply, rowTerm_arc_apply]
  have d : ∀ k, μ.rowDown (Fin.natAdd _ k) w = 0 := fun k => μ.rowDown_baseChain _
  have di : μ.rowDown (Fin.natAdd _ i) (μ.addArc i w) = w := by
    rw [rowDown_addArc_self, d, map_zero, sub_zero]
  have dj : μ.rowDown (Fin.natAdd _ j) (μ.addArc j w) = w := by
    rw [rowDown_addArc_self, d, map_zero, sub_zero]
  have dij : μ.rowDown (Fin.natAdd _ i) (μ.addArc j w) = 0 := by
    rw [rowDown_addArc_of_ne _ hij, d, map_zero, neg_zero]
  have dji : μ.rowDown (Fin.natAdd _ j) (μ.addArc i w) = 0 := by
    rw [rowDown_addArc_of_ne _ hij.symm, d, map_zero, neg_zero]
  have c : μ.addArc i (μ.addArc j w) = -μ.addArc j (μ.addArc i w) :=
    μ.addArc_addArc_comm hij w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT, d, d, smul_zero, smul_zero, add_zero, add_zero]
  · rw [hT, addArc_addArc_self, di, dji, smul_zero, smul_zero, zero_add, add_zero]
  · rw [hT, addArc_addArc_self, dj, dij, c, smul_zero, smul_zero, zero_add, add_zero, smul_neg]
    exact (sub_eq_neg_add _ _).symm
  · rw [hT, rowDown_addArc_self, dji, map_zero, sub_zero, rowDown_addArc_of_ne _ hij, di,
      μ.addArc_addArc_comm hij, addArc_addArc_self, addArc_addArc_self, map_zero, neg_zero,
      smul_zero, smul_zero, zero_add, zero_add, smul_neg]
    exact (sub_eq_neg_add _ _).symm

/-- The cell of two arcs is their product up to sign. -/
lemma cell_eq_smul_word {i j : Fin μ.arcs.length} (h : i ≠ j) :
    ∃ q : ℚ, q * q = 1 ∧ μ.cell ∅ {Fin.natAdd _ i, Fin.natAdd _ j} 1 =
      q • μ.addArc j (μ.addArc i μ.baseChain) := by
  have e := μ.cell_pair h.symm
  rcases neg_one_pow_eq_or μ.Ring
    ((({Fin.natAdd _ j, Fin.natAdd _ i} : Finset (Fin μ.numRows)).filter
      fun x => (Fin.natAdd _ j : Fin μ.numRows) < x).card) with hσ | hσ
  · refine ⟨1, one_mul 1, ?_⟩
    rw [e, Finset.pair_comm, koszulSign, hσ, one_smul, one_smul]
  · refine ⟨-1, by norm_num, ?_⟩
    rw [e, Finset.pair_comm, koszulSign, hσ]
    funext s S
    simp

lemma neg_mem_part {p : ZMod 2} {i j : ℤ} {v : μ.Chain} (hv : v ∈ μ.part n p i j) :
    -v ∈ μ.part n p i j := by
  rw [← neg_one_smul ℚ v]
  exact μ.smul_mem_part n _ hv

lemma sub_mem_part {p : ZMod 2} {i j : ℤ} {u v : μ.Chain} (hu : u ∈ μ.part n p i j)
    (hv : v ∈ μ.part n p i j) : u - v ∈ μ.part n p i j := by
  rw [sub_eq_add_neg]
  exact μ.add_mem_part n hu (μ.neg_mem_part n hv)

end LinkMarking

namespace DiagramMatching

variable {D : LinkDiagram} {b : D.SaddleBand} {L : DiagramMatching D (D.saddle b)}

/-- Every crossing, and every mark, is outside a saddle. -/
lemma IsSaddle.outside (hL : L.IsSaddle b) :
    (∀ c, L.crossings c ≠ none) ∧ (∀ c, L.symm.crossings c ≠ none) ∧
      ∀ m, L.marks m ≠ none := by
  have hc : ∀ c, c ∈ L.crossings c := fun c => (hL.1.1 c c).2 ⟨Finset.notMem_empty _, rfl⟩
  refine ⟨fun c h => ?_, fun c h => ?_, fun m h => ?_⟩
  · exact Option.not_mem_none _ (h ▸ hc c)
  · exact Option.not_mem_none _ (h ▸ (PEquiv.mem_iff_mem L.crossings).2 (hc c))
  · obtain ⟨z, hz, -⟩ := (hL.1.2.2.2.2.1 m).1 h
    exact absurd hz List.not_mem_nil

open scoped Classical in
/-- The arcs inside a saddle are any two different ones. -/
lemma IsSaddle.innerRows_eq (hL : L.IsSaddle b) {i j : Fin L.marking.arcs.length} (hij : i ≠ j)
    (hi : L.arcs i = none) (hj : L.arcs j = none) :
    L.innerRows = {Fin.natAdd _ i, Fin.natAdd _ j} := by
  obtain ⟨hcr, -, -⟩ := hL.outside
  have hcard : (Finset.univ.filter fun k => L.arcs k = none).card = 2 := by
    rw [← hL.1.2.2.2.2.2.2.2.2.1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : ({i, j} : Finset (Fin L.marking.arcs.length)) =
      Finset.univ.filter fun k => L.arcs k = none :=
    Finset.eq_of_subset_of_card_le
      (fun k hk => by
        rcases Finset.mem_insert.1 hk with rfl | hk
        · simp [hi]
        · obtain rfl := Finset.mem_singleton.1 hk
          simp [hj])
      (by rw [hcard, Finset.card_pair hij])
  rw [DiagramMatching.innerRows_eq hcr {i, j} fun k => by rw [he]; simp]
  simp

open scoped Classical in
/-- The arcs inside after a saddle are any two different ones. -/
lemma IsSaddle.innerRows'_eq (hL : L.IsSaddle b) {i j : Fin L.marking'.arcs.length} (hij : i ≠ j)
    (hi : L.arcs.symm i = none) (hj : L.arcs.symm j = none) :
    L.innerRows' = {Fin.natAdd _ i, Fin.natAdd _ j} := by
  obtain ⟨-, hcr', -⟩ := hL.outside
  have hcard : (Finset.univ.filter fun k => L.arcs.symm k = none).card = 2 := by
    rw [← hL.1.2.2.2.2.2.2.2.2.2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have he : ({i, j} : Finset (Fin L.marking'.arcs.length)) =
      Finset.univ.filter fun k => L.arcs.symm k = none :=
    Finset.eq_of_subset_of_card_le
      (fun k hk => by
        rcases Finset.mem_insert.1 hk with rfl | hk
        · simp [hi]
        · obtain rfl := Finset.mem_singleton.1 hk
          simp [hj])
      (by rw [hcard, Finset.card_pair hij])
  refine (DiagramMatching.innerRows_eq (L := L.symm) hcr' {i, j} fun k => ?_).trans ?_
  · exact (Finset.ext_iff.1 he k).trans
      (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
  · exact (Finset.map_insert _ _ _).trans (congrArg (insert _) (Finset.map_singleton _ _))

/-- The sum of the monomials of degree `n - 1` raises the quantum degree by `2 (n - 1)`. -/
lemma halfTripleSum_smul_mem_part {E : LinkDiagram} (μ : LinkMarking E) (n : ℕ)
    (i j k : μ.InternalMark) {p : ZMod 2} {h q : ℤ} {v : μ.Chain} (hv : v ∈ μ.part n p h q) :
    halfTripleSum n (X i : μ.Ring) (X j) (X k) • v ∈
      μ.part n p h (q + 2 * ((n : ℤ) - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [halfTripleSum, Finset.range_zero, Finset.sum_empty, smul_zero, zero_smul]
    exact μ.zero_mem_part 0
  have hP : (halfTripleSum n (X i : μ.Ring) (X j) (X k)).IsHomogeneous (n - 1) := by
    rw [halfTripleSum, ← algebraMap_smul μ.Ring, smul_eq_mul]
    refine IsHomogeneous.C_mul ?_ _
    refine IsHomogeneous.sum _ _ _ fun a ha => IsHomogeneous.sum _ _ _ fun c hc => ?_
    have ha' := Finset.mem_range.1 ha
    have hc' := Finset.mem_range.1 hc
    have h := ((isHomogeneous_X_pow i a).mul (isHomogeneous_X_pow j c)).mul
      (isHomogeneous_X_pow (R := MvPolynomial (Fin 0) ℚ) k (n - 1 - a - c))
    rwa [show a + c + (n - 1 - a - c) = n - 1 by omega] at h
  have h' := μ.smul_mem_part_of_isHomogeneous n hP hv
  rwa [Nat.cast_sub hn, Nat.cast_one] at h'

variable {n : ℕ} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- The exchanged arcs of a saddle map are different. -/
lemma IsSaddleMap.arcs_ne {j₁ j₂ : Fin L.marking.arcs.length}
    {j₁' j₂' : Fin L.marking'.arcs.length} {x : Fin 4 → L.marking.InternalMark}
    {y : Fin 4 → L.marking'.InternalMark} {a : ℚ} (ha : a ≠ 0) (hy : ∀ i, y i ∈ L.marks (x i))
    (e₁ : L.marking.arcs.get j₁ = (X (x 0), X (x 3)))
    (e₂ : L.marking.arcs.get j₂ = (X (x 2), X (x 1)))
    (e₁' : L.marking'.arcs.get j₁' = (X (y 0), X (y 1)))
    (e₂' : L.marking'.arcs.get j₂' = (X (y 2), X (y 3)))
    (hf : f (L.marking.addArc j₂ (L.marking.addArc j₁ L.marking.baseChain)) =
      a • (L.marking'.addArc j₁' L.marking'.baseChain +
        L.marking'.addArc j₂' L.marking'.baseChain)) :
    j₁ ≠ j₂ ∧ j₁' ≠ j₂' := by
  have h₁ : j₁ ≠ j₂ := by
    rintro rfl
    rw [LinkMarking.addArc_addArc_self, map_zero] at hf
    have h := congrArg (fun v : L.marking'.Chain => v ∅ {Fin.natAdd _ j₁'})
      (hf.trans (by rw [← LinkMarking.cell_singleton, ← LinkMarking.cell_singleton]))
    by_cases hj : j₁' = j₂' <;> simp [LinkMarking.cell, hj, ← two_mul] at h <;>
      rcases smul_eq_zero.1 h.symm with h | h <;> first | exact ha h | simp at h
  refine ⟨h₁, fun h => h₁ (L.marking.arc_ext ?_)⟩
  subst h
  have h3 : y 1 = y 3 := X_injective (congrArg Prod.snd (e₁'.symm.trans e₂'))
  have h0 : y 0 = y 2 := X_injective (congrArg Prod.fst (e₁'.symm.trans e₂'))
  have x3 : x 1 = x 3 := L.marks.inj (hy 1) (h3 ▸ hy 3)
  rw [e₁, e₂]
  simp [x3]

/-- The renaming of the marks of a saddle map. -/
lemma markHom_arcPolynomial {m l : L.marking.InternalMark} {m' l' : L.marking'.InternalMark}
    (hm : m' ∈ L.marks m) (hl : l' ∈ L.marks l) :
    L.markHom (arcPolynomial n (X m) (X l)) = arcPolynomial n (X m') (X l') := by
  rw [← L.markHom_X hm, ← L.markHom_X hl]
  exact map_arcPolynomial (L.markHom : L.marking.Ring →+* L.marking'.Ring) n _ _

/-- A map of a saddle anticommutes with the factorizations inside on the four chains of its
arcs. -/
lemma IsSaddleMap.innerTotal_comm (hf : L.IsSaddleMap n f) :
    ∀ v ∈ L.outerFree, L.innerTotal' n (f v) = (-1 : ℚ) ^ (1 : ZMod 2).val •
      f (L.innerTotal n v) := by
  classical
  obtain ⟨hL, hlin, j₁, j₂, j₁', j₂', x, y, a, hsign, hj₁, hj₂, hj₁', hj₂', hy, e₁, e₂, e₁', e₂',
    h₀, h₁₂, h₁, h₂⟩ := hf
  have ha : a ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
  obtain ⟨hne, hne'⟩ := IsSaddleMap.arcs_ne ha hy e₁ e₂ e₁' e₂' h₁₂
  obtain ⟨hcr, -, hall⟩ := IsSaddle.outside hL
  have hrows := IsSaddle.innerRows_eq hL hne hj₁ hj₂
  have hrows' := IsSaddle.innerRows'_eq hL hne' hj₁' hj₂'
  have hT : L.innerTotal n = L.marking.rowTerm n (Fin.natAdd _ j₁) +
      L.marking.rowTerm n (Fin.natAdd _ j₂) := by
    rw [innerTotal, hrows, Finset.sum_pair ((Fin.natAdd_injective _ _).ne hne)]
  have hT' : L.innerTotal' n = L.marking'.rowTerm n (Fin.natAdd _ j₁') +
      L.marking'.rowTerm n (Fin.natAdd _ j₂') := by
    rw [innerTotal', hrows', Finset.sum_pair ((Fin.natAdd_injective _ _).ne hne')]
  have hsmul : ∀ P v, f (P • v) = L.markHom P • f v := hlin.map_smul_markHom hall
  have hTs : ∀ (P : L.marking.Ring) v, L.innerTotal n (P • v) = P • L.innerTotal n v :=
    fun P v => (L.inner_smul n P v).1
  have hTs' : ∀ (P : L.marking'.Ring) v, L.innerTotal' n (P • v) = P • L.innerTotal' n v :=
    fun P v => by
      simp only [innerTotal', LinearMap.sum_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun r _ => funext fun s =>
        map_smul (koszulTerm (L.marking'.first n s) (L.marking'.second s) r) P (v s)
  set w := L.marking'.baseChain with hw
  set v₀ := L.marking.baseChain with hv₀
  obtain ⟨t₀, t₁, t₂, t₁₂⟩ := L.marking.twoTerms_apply n hne
  obtain ⟨s₀, s₁, s₂, s₁₂⟩ := L.marking'.twoTerms_apply n hne'
  simp only [← hT, e₁, e₂, ← hv₀] at t₀ t₁ t₂ t₁₂
  simp only [← hT', e₁', e₂', ← hw] at s₀ s₁ s₂ s₁₂
  rw [← algebraMap_smul L.marking'.Ring a] at h₀ h₁₂ h₁ h₂
  set α : L.marking'.Ring := algebraMap ℚ L.marking'.Ring a
  intro v hv
  generalize L.innerTotal' n = T' at s₀ s₁ s₂ s₁₂ hTs' ⊢
  generalize L.innerTotal n = T at t₀ t₁ t₂ t₁₂ hTs ⊢
  obtain ⟨k₀, k₁, k₂, k₁₂⟩ := saddle_anticomm (M := L.marking'.Chain) n
    (fun i => (X (y i) : L.marking'.Ring)) α (fun v => T' v)
    (fun u v => map_add T' u v) hTs' (w := w)
    (w₁ := L.marking'.addArc j₁' w) (w₂ := L.marking'.addArc j₂' w)
    (w₁₂ := L.marking'.addArc j₂' (L.marking'.addArc j₁' w)) s₀ s₁ s₂ s₁₂
  let g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain := T' ∘ₗ f + f ∘ₗ T
  have hg : ∀ P u, g (P • u) = L.markHom P • g u := fun P u => by
    simp only [g, LinearMap.add_apply, LinearMap.comp_apply, hsmul, hTs, hTs', smul_add]
  have hX : ∀ i k, L.markHom (X (x i) - X (x k)) = X (y i) - X (y k) := fun i k => by
    rw [map_sub, L.markHom_X (hy i), L.markHom_X (hy k)]
  have hP : ∀ i k, L.markHom (arcPolynomial n (X (x i)) (X (x k))) =
      arcPolynomial n (X (y i)) (X (y k)) := fun i k => markHom_arcPolynomial (hy i) (hy k)
  have g₀ : g v₀ = 0 := by
    show T' (f v₀) + f (T v₀) = 0
    rw [t₀, map_add, hsmul, hsmul, hP, hP, h₀, h₁, h₂]
    exact k₀
  have g₁ : g (L.marking.addArc j₁ v₀) = 0 := by
    show T' (f _) + f (T _) = 0
    rw [t₁, map_add, hsmul, hsmul, hP, hX, h₀, h₁, h₁₂]
    exact k₁
  have g₂ : g (L.marking.addArc j₂ v₀) = 0 := by
    show T' (f _) + f (T _) = 0
    rw [t₂, map_sub, hsmul, hsmul, hP, hX, h₀, h₂, h₁₂]
    exact k₂
  have g₁₂ : g (L.marking.addArc j₂ (L.marking.addArc j₁ v₀)) = 0 := by
    show T' (f _) + f (T _) = 0
    rw [t₁₂, map_sub, hsmul, hsmul, hX, hX, h₁, h₂, h₁₂]
    exact k₁₂
  have hcell : ∀ S ⊆ L.innerRows, ∀ P, g (L.marking.cell ∅ S P) = 0 := by
    intro S hS P
    rw [← mul_one P, LinkMarking.cell_smul, hg]
    rw [hrows] at hS
    suffices h : g (L.marking.cell ∅ S 1) = 0 by rw [h, smul_zero]
    rcases eq_of_subset_pair hS with rfl | rfl | rfl | rfl
    · exact g₀
    · rw [LinkMarking.cell_singleton]; exact g₁
    · rw [LinkMarking.cell_singleton]; exact g₂
    · obtain ⟨q, -, e⟩ := L.marking.cell_eq_smul_word hne
      rw [e, map_smul]
      exact (congrArg (q • ·) g₁₂).trans (smul_zero q)
  have h : g v = 0 := by
    rw [eq_sum_cell hcr hv, map_sum]
    exact Finset.sum_eq_zero fun S hS => hcell S (Finset.mem_powerset.1 hS) _
  rw [ZMod.val_one, pow_one]
  exact (eq_neg_of_add_eq_zero_left h).trans (neg_one_smul ℚ _).symm

/-- The quantum degree of a map of a saddle is `n - 1`. -/
lemma IsSaddleMap.isHomogeneous (hf : L.IsSaddleMap n f) :
    L.IsHomogeneous n 1 0 ((1 - (n : ℤ)) * (MovieStep.saddle D b).degree) f := by
  classical
  obtain ⟨hL, hlin, j₁, j₂, j₁', j₂', x, y, a, hsign, hj₁, hj₂, hj₁', hj₂', hy, e₁, e₂, e₁', e₂',
    h₀, h₁₂, h₁, h₂⟩ := hf
  have ha : a ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
  obtain ⟨hne, hne'⟩ := IsSaddleMap.arcs_ne ha hy e₁ e₂ e₁' e₂' h₁₂
  obtain ⟨hcr, -, hall⟩ := IsSaddle.outside hL
  refine hlin.isHomogeneous_of_values hcr (p := 1) (d := 0)
    (L.markHom.toLinearMap.restrictScalars ℚ)
    (fun P k hP => .inr ⟨k, L.isHomogeneous_markHom hP, (add_zero _).symm⟩)
    (fun S => f (L.marking.cell ∅ S 1))
    (fun S _ P => by
      conv_lhs => rw [← mul_one P, LinkMarking.cell_smul, hlin.map_smul_markHom hall]
      rfl)
    fun S hS => ?_
  have hdeg : (1 - (n : ℤ)) * (MovieStep.saddle D b).degree = (n : ℤ) - 1 := by
    show (1 - (n : ℤ)) * -1 = _
    ring
  rw [hdeg, sub_zero]
  set w := L.marking'.baseChain
  have hw : w ∈ L.marking'.part n 0 0 (resolutionShift n D ∅) :=
    L.marking'.baseChain_mem_part n
  have hw₁ := L.marking'.addArc_mem_part n j₁' hw
  have hw₂ := L.marking'.addArc_mem_part n j₂' hw
  have hw₁₂ := L.marking'.addArc_mem_part n j₂' hw₁
  have he : ∀ {i j k : Fin 4} {p : ZMod 2} {t : ℤ} {v : L.marking'.Chain},
      v ∈ L.marking'.part n p 0 t →
      halfTripleSum n (X (y i) : L.marking'.Ring) (X (y j)) (X (y k)) • v ∈
        L.marking'.part n p 0 (t + 2 * ((n : ℤ) - 1)) :=
    fun hv => halfTripleSum_smul_mem_part _ n _ _ _ hv
  rw [IsSaddle.innerRows_eq hL hne hj₁ hj₂] at hS
  rcases eq_of_subset_pair hS with rfl | rfl | rfl | rfl
  · show f L.marking.baseChain ∈ _
    rw [h₀, add_smul, add_smul, Finset.card_empty, Nat.cast_zero, Nat.cast_zero, zero_add,
      zero_mul, zero_add, show resolutionShift n D ∅ + ((n : ℤ) - 1) =
        resolutionShift n D ∅ + (1 - n) + 2 * ((n : ℤ) - 1) by ring]
    exact L.marking'.smul_mem_part n _ (L.marking'.sub_mem_part n
      (L.marking'.add_mem_part n (he hw₁) (he hw₁)) (L.marking'.add_mem_part n (he hw₂) (he hw₂)))
  · rw [LinkMarking.cell_singleton, h₁, add_smul, Finset.card_singleton, Nat.cast_one,
      Nat.cast_one, show (1 : ZMod 2) + 1 = 0 from by decide,
      show 1 * (1 - (n : ℤ)) + resolutionShift n D ∅ + ((n : ℤ) - 1) = resolutionShift n D ∅ by
        ring]
    refine L.marking'.neg_mem_part n (L.marking'.smul_mem_part n _
      (L.marking'.add_mem_part n hw ?_))
    rw [show resolutionShift n D ∅ = resolutionShift n D ∅ + (1 - (n : ℤ)) + (1 - n) +
      2 * ((n : ℤ) - 1) by ring]
    exact L.marking'.add_mem_part n (he hw₁₂) (he hw₁₂)
  · rw [LinkMarking.cell_singleton, h₂, add_smul, Finset.card_singleton, Nat.cast_one,
      Nat.cast_one, show (1 : ZMod 2) + 1 = 0 from by decide,
      show 1 * (1 - (n : ℤ)) + resolutionShift n D ∅ + ((n : ℤ) - 1) = resolutionShift n D ∅ by
        ring]
    refine L.marking'.smul_mem_part n _ (L.marking'.sub_mem_part n hw ?_)
    rw [show resolutionShift n D ∅ = resolutionShift n D ∅ + (1 - (n : ℤ)) + (1 - n) +
      2 * ((n : ℤ) - 1) by ring]
    exact L.marking'.add_mem_part n (he hw₁₂) (he hw₁₂)
  · obtain ⟨c, -, e⟩ := L.marking.cell_eq_smul_word hne
    rw [e, map_smul, h₁₂, Finset.card_pair ((Fin.natAdd_injective _ _).ne hne), Nat.cast_ofNat,
      Nat.cast_ofNat, show (2 : ZMod 2) + 1 = 0 + 1 from by decide,
      show 2 * (1 - (n : ℤ)) + resolutionShift n D ∅ + ((n : ℤ) - 1) =
        resolutionShift n D ∅ + (1 - n) by ring]
    exact L.marking'.smul_mem_part n _ (L.marking'.smul_mem_part n _
      (L.marking'.add_mem_part n hw₁ hw₂))

/-- A map of a saddle is a chain map. -/
theorem IsSaddleMap.isChainMap (hf : L.IsSaddleMap n f) :
    L.IsChainMap n 1 ((1 - (n : ℤ)) * (MovieStep.saddle D b).degree) f :=
  hf.2.1.isChainMap_of_inner (IsSaddle.outside hf.1).1 (IsSaddle.outside hf.1).2.1
    hf.isHomogeneous hf.innerTotal_comm

/-- A map of a saddle is not null-homotopic, also where fewer arcs are matched. -/
theorem IsSaddleMap.not_isNullHomotopic_restrict (hn : 0 < n) (hf : L.IsSaddleMap n f) {σ τ α}
    (hσ' : σ = L.crossings) (hτ : τ = L.marks) (hα : α ≤ L.arcs) {hσ hslot harc} (q : ℤ) :
    ¬ (L.restrict σ τ α hσ hslot harc).IsNullHomotopic n 1 q f := by
  classical
  subst hσ' hτ
  obtain ⟨hL, hlin, j₁, j₂, j₁', j₂', x, y, a, hsign, hj₁, hj₂, hj₁', hj₂', hy, e₁, e₂, e₁', e₂',
    h₀, h₁₂, h₁, h₂⟩ := hf
  have ha : a ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
  obtain ⟨hne, hne'⟩ := IsSaddleMap.arcs_ne ha hy e₁ e₂ e₁' e₂' h₁₂
  obtain ⟨hcr, hcr', hall⟩ := IsSaddle.outside hL
  have hin : ∀ {j}, L.arcs j = none → α j = none := fun hj =>
    Option.eq_none_iff_forall_not_mem.2 fun j' h =>
      Option.eq_none_iff_forall_not_mem.1 hj j' (hα _ j' h)
  let M := L.restrict L.crossings L.marks α hσ hslot harc
  refine (hlin.restrict le_rfl hα).not_isNullHomotopic_of_marks (L := M) hn hcr hcr' hall
    (addArc_mem_outerFree (L := M) (hin hj₂)
      (addArc_mem_outerFree (L := M) (hin hj₁) (baseChain_mem_outerFree (L := M))))
    (s := ∅) (S := {Fin.natAdd _ j₁'}) ?_
  show constantCoeff (f (L.marking.addArc j₂ (L.marking.addArc j₁ L.marking.baseChain)) ∅
    ({Fin.natAdd _ j₁'} : Finset (Fin L.marking'.numRows))) ≠ 0
  rw [h₁₂, ← LinkMarking.cell_singleton, ← LinkMarking.cell_singleton,
    ← algebraMap_smul L.marking'.Ring a]
  simp [LinkMarking.cell, hne', ha]

/-- A map of a saddle is not null-homotopic. -/
theorem IsSaddleMap.not_isNullHomotopic (hn : 0 < n) (hf : L.IsSaddleMap n f) (q : ℤ) :
    ¬ L.IsNullHomotopic n 1 q f :=
  hf.not_isNullHomotopic_restrict (hσ := le_rfl) (hslot := L.slot_eq) (harc := L.arc_eq)
    hn rfl rfl le_rfl q

/-- Every saddle whose arcs inside exchange their heads has a map `η`. -/
theorem exists_isSaddleMap (hL : L.IsSaddle b) (hx : L.HasExchangedArcs) (n : ℕ) :
    ∃ f, L.IsSaddleMap n f := by
  classical
  obtain ⟨j₁, j₂, j₁', j₂', x, y, hinj, hj₁, hj₂, hj₁', hj₂', hy, e₁, e₂, e₁', e₂'⟩ := hx
  have hne : j₁ ≠ j₂ := fun h => by
    subst h
    exact absurd (hinj (X_injective (congrArg Prod.fst (e₁.symm.trans e₂)))) (by decide)
  obtain ⟨c, hc, hcell⟩ := L.marking.cell_eq_smul_word hne
  let e := fun i j k : Fin 4 =>
    halfTripleSum n (X (y i) : L.marking'.Ring) (X (y j)) (X (y k))
  let w := L.marking'.baseChain
  let w₁ := L.marking'.addArc j₁' w
  let w₂ := L.marking'.addArc j₂' w
  let w₁₂ := L.marking'.addArc j₂' w₁
  let r₁ : Fin L.marking.numRows := Fin.natAdd _ j₁
  let r₂ : Fin L.marking.numRows := Fin.natAdd _ j₂
  let val : Finset (Fin L.marking.numRows) → L.marking'.Chain := fun S =>
    if r₁ ∈ S then (if r₂ ∈ S then c • (w₁ + w₂) else -(w + (e 0 1 2 + e 1 2 3) • w₁₂))
    else if r₂ ∈ S then w - (e 0 2 3 + e 0 1 3) • w₁₂
    else (e 0 1 2 + e 0 1 3) • w₁ - (e 0 2 3 + e 1 2 3) • w₂
  have hw : w ∈ L.symm.outerFree := baseChain_mem_outerFree (L := L.symm)
  have hw₁ : w₁ ∈ L.symm.outerFree := addArc_mem_outerFree (L := L.symm) hj₁' hw
  have hw₂ : w₂ ∈ L.symm.outerFree := addArc_mem_outerFree (L := L.symm) hj₂' hw
  have hw₁₂ : w₁₂ ∈ L.symm.outerFree := addArc_mem_outerFree (L := L.symm) hj₂' hw₁
  have hval : ∀ S, val S ∈ L.symm.outerFree := fun S => by
    simp only [val]
    split_ifs
    · rw [← algebraMap_smul L.marking'.Ring c]
      exact Submodule.smul_mem _ _ (L.symm.outerFree.add_mem hw₁ hw₂)
    · exact L.symm.outerFree.neg_mem (L.symm.outerFree.add_mem hw (Submodule.smul_mem _ _ hw₁₂))
    · exact L.symm.outerFree.sub_mem hw (Submodule.smul_mem _ _ hw₁₂)
    · exact L.symm.outerFree.sub_mem (Submodule.smul_mem _ _ hw₁) (Submodule.smul_mem _ _ hw₂)
  obtain ⟨f, hf, hfv⟩ := L.exists_isOutsideLinear_of_values 1
    (L.markHom.toLinearMap.restrictScalars ℚ)
    (fun m m' hm P => by simp [L.markHom_X hm]) val fun S _ => hval S
  have hin : ∀ {j}, L.arcs j = none → Fin.natAdd _ j ∈ L.innerRows :=
    fun h => (L.natAdd_mem_innerRows _).2 h
  have key : ∀ S ⊆ L.innerRows, f (L.marking.cell ∅ S 1) = val S := fun S hS => by
    rw [hfv S hS]
    simp
  have hne' : r₁ ≠ r₂ := (Fin.natAdd_injective _ _).ne hne
  refine ⟨f, hL, hf, j₁, j₂, j₁', j₂', x, y, 1, .inl rfl, hj₁, hj₂, hj₁', hj₂', hy, e₁, e₂,
    e₁', e₂', ?_, ?_, ?_, ?_⟩
  · rw [LinkMarking.baseChain_eq, key ∅ (Finset.empty_subset _), one_smul]
    simp [val, w₁, w₂, w, e]
  · have h := congrArg (fun v => c • f v) hcell
    simp only [map_smul, smul_smul, hc, one_smul] at h
    rw [← h, key _ (Finset.insert_subset (hin hj₁) (Finset.singleton_subset_iff.2 (hin hj₂)))]
    simp [val, r₁, r₂, smul_smul, hc, w₁, w₂, w]
  · rw [← LinkMarking.cell_singleton, key _ (Finset.singleton_subset_iff.2 (hin hj₁)), one_smul]
    simp [val, r₁, r₂, hne'.symm, w₁₂, w₁, w, e]
  · rw [← LinkMarking.cell_singleton, key _ (Finset.singleton_subset_iff.2 (hin hj₂)), one_smul]
    simp [val, r₁, r₂, hne', w₁₂, w₁, w, e]

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky
