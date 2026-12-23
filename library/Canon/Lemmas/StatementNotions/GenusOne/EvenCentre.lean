/-
The even part of the l-centre of the quantum group of a reductive group at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.DCK.DecreasingMonomials
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalMap
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# The even part of the `l`-centre

The quantum group `U` of `G` at a root of unity of odd order `l` has a basis of products of root
vectors `F_β`, a torus element and root vectors `E_β`.  The `l`-centre is the span of those whose
exponents and weights are multiples of `l`, and the even part lies in the span of those in which the
weights of the torus element and of the `E_β` have an even sum.

## Main results

* `QuantumGroup.Uq.latticeSpecialization.exists_E_mul_F_eq`: `E_i F_j - F_j E_i` in `U`.
* `StatementNotions.GenusOne.powerPart_inf_evenPart_le`: the even part of the `l`-centre.
-/

open QuantumGroup

noncomputable section

namespace QuantumGroup.Uq.latticeSpecialization

variable {I Λ k : Type*} [AddCommGroup Λ] {C : CartanDatum I} [Field k] {R : LatticeDatum C Λ}
  {ζ : kˣ}

/-- `E_i F_j - F_j E_i` is a multiple of `K_i - K_i⁻¹`. -/
theorem exists_E_mul_F_eq (hg : IsGoodValue C ζ) (i j : I) : ∃ c : k, E k R ζ i * F k R ζ j =
    F k R ζ j * E k R ζ i + c • (K k R ζ (R.root i) - K k R ζ (-R.root i)) := by
  by_cases h : i = j
  · subst h
    have h1 := congrArg (ofRootLattice R ∘ specHom hg)
      (Uq.E_mul_F_sub (k := k) (q := ζ) (R := RootDatum.rootLattice C) i)
    simp only [Function.comp_apply, map_sub, map_mul, map_smul, specHom_E, specHom_F, specHom_K,
      ofRootLattice_E, ofRootLattice_F, ofRootLattice_K, map_neg, rootSum_root] at h1
    exact ⟨_, eq_add_of_sub_eq' h1⟩
  · have h1 := congrArg (ofRootLattice R ∘ specHom hg)
      (Uq.E_mul_F_comm (k := k) (q := ζ) (R := RootDatum.rootLattice C) h)
    simp only [Function.comp_apply, map_mul, specHom_E, specHom_F, ofRootLattice_E,
      ofRootLattice_F] at h1
    exact ⟨0, by rw [h1, zero_smul, add_zero]⟩

end QuantumGroup.Uq.latticeSpecialization

namespace StatementNotions.GenusOne

variable {I Λ k : Type*} [AddCommGroup Λ] {C : CartanDatum I} [Field k] {R : LatticeDatum C Λ}
  {ζ : kˣ}

/-- The elements whose products with a subspace lie in it. -/
private def leftOrder {A : Type*} [Ring A] [Algebra k A] (S : Submodule k A) : Subalgebra k A where
  carrier := {a | ∀ u ∈ S, a * u ∈ S}
  mul_mem' ha hb u hu := by
    rw [mul_assoc]
    exact ha _ (hb u hu)
  add_mem' ha hb u hu := by
    rw [add_mul]
    exact add_mem (ha u hu) (hb u hu)
  algebraMap_mem' r u hu := by
    rw [← Algebra.smul_def]
    exact S.smul_mem r hu

/-- Left multiples of a span. -/
private theorem mul_mem_of_span {A : Type*} [Ring A] [Algebra k A] {S : Set A} {W : Submodule k A}
    {a u : A} (hu : u ∈ Submodule.span k S) (h : ∀ s ∈ S, a * s ∈ W) : a * u ∈ W :=
  (Submodule.span_le (p := W.comap (LinearMap.mulLeft k a))).2 h hu

/-- Products with three factors, two of which are in spans. -/
private theorem mul_mul_mem {A : Type*} [Ring A] [Algebra k A] {S T : Set A} {W : Submodule k A}
    {f x e : A} (hf : f ∈ Submodule.span k S) (he : e ∈ Submodule.span k T)
    (h : ∀ s ∈ S, ∀ t ∈ T, s * x * t ∈ W) : f * x * e ∈ W := by
  induction hf, he using Submodule.span_induction₂ with
  | mem_mem s t hs ht => exact h s hs t ht
  | zero_left | zero_right => simp
  | add_left a b c _ _ _ ha hb => rw [add_mul, add_mul]; exact add_mem ha hb
  | add_right a b c _ _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul_left r a b _ _ h => rw [smul_mul_assoc, smul_mul_assoc]; exact W.smul_mem r h
  | smul_right r a b _ _ h => rw [mul_smul_comm]; exact W.smul_mem r h

open Uq.latticeSpecialization

variable (k R ζ) in
/-- The span of the products of the `F_i`, a torus element and the `E_i` in which the weights of the
two latter add up to `c` modulo two. -/
private def parityPart (c : Λ) : Submodule k (Uq.latticeSpecialization k R ζ) :=
  Submodule.span k {u | ∃ (v w : List I) (y z : Λ), y + (w.map R.root).sum = c + 2 • z ∧
    (v.map (F k R ζ)).prod * (K k R ζ y * (w.map (E k R ζ)).prod) = u}

/-- `K_x` changes the weight. -/
private theorem K_mul_mem {c : Λ} {u : Uq.latticeSpecialization k R ζ} (hu : u ∈ parityPart k R ζ c)
    (x z : Λ) : K k R ζ x * u ∈ parityPart k R ζ (c + x + 2 • z) := by
  refine mul_mem_of_span hu ?_
  rintro _ ⟨v, w, y, t, h, rfl⟩
  rw [← mul_assoc, K_mul_of_mem_span_F x (Submodule.subset_span ⟨v, rfl, rfl⟩), smul_mul_assoc,
    mul_assoc, ← mul_assoc (K k R ζ x), K_mul_K]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, w, x + y, t - z, ?_, rfl⟩)
  rw [add_assoc, h, smul_sub]
  abel

/-- `F_i` does not change the weight. -/
private theorem F_mul_mem {c : Λ} {u : Uq.latticeSpecialization k R ζ} (hu : u ∈ parityPart k R ζ c)
    (i : I) : F k R ζ i * u ∈ parityPart k R ζ c := by
  refine mul_mem_of_span hu ?_
  rintro _ ⟨v, w, y, t, h, rfl⟩
  rw [← mul_assoc]
  exact Submodule.subset_span ⟨i :: v, w, y, t, h, by rw [List.map_cons, List.prod_cons]⟩

/-- `E_i` changes the weight. -/
private theorem E_mul_mem (hg : Uq.IsGoodValue C ζ) {c : Λ} {u : Uq.latticeSpecialization k R ζ}
    (hu : u ∈ parityPart k R ζ c) (i : I) : E k R ζ i * u ∈ parityPart k R ζ (c + R.root i) := by
  refine mul_mem_of_span hu ?_
  rintro _ ⟨v, w, y, t, h, rfl⟩
  induction v with
  | nil =>
    rw [List.map_nil, List.prod_nil, one_mul, ← mul_assoc,
      (eq_inv_smul_iff₀ (Units.ne_zero _)).2 (K_mul_E (R := R) (ζ := ζ) y i).symm, smul_mul_assoc,
      mul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], i :: w, y, t, ?_, ?_⟩)
    · rw [List.map_cons, List.sum_cons, add_left_comm, h]
      abel
    · rw [List.map_nil, List.prod_nil, one_mul, List.map_cons, List.prod_cons]
  | cons j v ih =>
    set X := (v.map (F k R ζ)).prod * (K k R ζ y * (w.map (E k R ζ)).prod) with hX
    have hXm : X ∈ parityPart k R ζ c := Submodule.subset_span ⟨v, w, y, t, h, rfl⟩
    obtain ⟨a, ha⟩ := exists_E_mul_F_eq (R := R) hg i j
    rw [List.map_cons, List.prod_cons, mul_assoc, ← hX, ← mul_assoc, ha, add_mul, mul_assoc,
      smul_mul_assoc, sub_mul]
    have h1 := K_mul_mem hXm (R.root i) 0
    have h2 := K_mul_mem hXm (-R.root i) (R.root i)
    rw [smul_zero, add_zero] at h1
    rw [show c + -R.root i + 2 • R.root i = c + R.root i by rw [two_smul]; abel] at h2
    exact add_mem (F_mul_mem ih j) (Submodule.smul_mem _ _ (sub_mem h1 h2))

variable (k R ζ) in
/-- The products of root vectors `F_β`, a torus element and root vectors `E_β`. -/
private def rootMonomial [DecidableEq I] (w : List I)
    (p : (Fin w.length → ℕ) × Λ × (Fin w.length → ℕ)) : Uq.latticeSpecialization k R ζ :=
  ofRootLattice R (Uq.specF C ζ w p.1) * K k R ζ p.2.1 * ofRootLattice R (Uq.specE C ζ w p.2.2)

/-- The weight of a word. -/
theorem rootSum_mapRange (v : List I) :
    Uq.rootSum R ((v.map fun i => Finsupp.single i 1).sum.mapRange (↑) Nat.cast_zero) =
      (v.map R.root).sum := by
  induction v with
  | nil => simp
  | cons i v ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.mapRange_add Nat.cast_add, map_add, ih,
      Finsupp.mapRange_single, List.map_cons, List.sum_cons, Nat.cast_one, ← Uq.rootSum_root]
    rfl

/-- The elements of even weight in the root vectors. -/
private theorem parityPart_zero_le [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) (hg : Uq.IsGoodValue C ζ) :
    parityPart k R ζ 0 ≤ Submodule.span k (rootMonomial k R ζ w ''
      {p | ∃ z, p.2.1 + Uq.rootSum R (C.wordWeight w p.2.2) = 2 • z}) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨v, v', y, z, h, rfl⟩
  have hF : (v.map (F k R ζ)).prod ∈ Submodule.span k (ofRootLattice R '' (Uq.specF C ζ w ''
      {n | C.wordWeight w n =
        (v.map fun i => Finsupp.single i 1).sum.mapRange (↑) Nat.cast_zero})) := by
    rw [← AlgHom.coe_toLinearMap, ← Submodule.map_span, Uq.span_specF hC hw hg]
    refine ⟨_, Submodule.subset_span ⟨v, rfl, rfl⟩, ?_⟩
    simp [map_list_prod, Function.comp_def]
  have hE : (v'.map (E k R ζ)).prod ∈ Submodule.span k (ofRootLattice R '' (Uq.specE C ζ w ''
      {n | C.wordWeight w n =
        (v'.map fun i => Finsupp.single i 1).sum.mapRange (↑) Nat.cast_zero})) := by
    rw [← AlgHom.coe_toLinearMap, ← Submodule.map_span, Uq.span_specE hC hw hg]
    refine ⟨_, Submodule.subset_span ⟨v', rfl, rfl⟩, ?_⟩
    simp [map_list_prod, Function.comp_def]
  rw [← mul_assoc]
  refine mul_mul_mem hF hE ?_
  rintro _ ⟨_, ⟨n, -, rfl⟩, rfl⟩ _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨(n, y, m), ⟨z, ?_⟩, rfl⟩
  change y + Uq.rootSum R (C.wordWeight w m) = _
  rw [hm, rootSum_mapRange, h, zero_add]

section Reductive

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {w : List I}

/-- The `l`-centre in the root vectors. -/
private theorem powerPart_le (hq : G.IsFrobeniusOrder q) (hw : G.cartan.IsLongestWord w) :
    Subalgebra.toSubmodule (powerPart G q) ≤ Submodule.span ℂ (rootMonomial ℂ G.weightDatum q w ''
      {p | (∀ r, orderOf q ∣ p.1 r) ∧ (∃ x, p.2.1 = orderOf q • x) ∧
        ∀ r, orderOf q ∣ p.2.2 r}) := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have hE := Uq.span_specE_powers G.isFiniteType hw hq.one_lt hq.odd hq.coprime hζ G.weightDatum
    (injective_rootSum_weightDatum G)
  have hF := Uq.span_specF_powers G.isFiniteType hw hq.one_lt hq.odd hq.coprime hζ G.weightDatum
    (injective_rootSum_weightDatum G)
  set Z := Algebra.adjoin ℂ (Set.range (E ℂ G.weightDatum q)) ⊓ Subalgebra.center ℂ _ with hZ
  set Z' := Algebra.adjoin ℂ (Set.range (F ℂ G.weightDatum q)) ⊓ Subalgebra.center ℂ _ with hZ'
  let T : Submodule ℂ (Uq.latticeSpecialization ℂ G.weightDatum q) := Submodule.span ℂ
    {u | ∃ f ∈ Z', ∃ x, ∃ e ∈ Z, f * K ℂ G.weightDatum q (orderOf q • x) * e = u}
  have hT : powerPart G q ≤ leftOrder T := by
    refine sup_le (sup_le (fun a ha u hu => mul_mem_of_span hu ?_) fun a ha u hu =>
      mul_mem_of_span hu ?_) (Algebra.adjoin_le ?_)
    · rintro _ ⟨f, hf, x, e, he, rfl⟩
      exact Submodule.subset_span ⟨f, hf, x, e * a, mul_mem he ha, by
        rw [← mul_assoc, Subalgebra.mem_center_iff.1 ha.2]⟩
    · rintro _ ⟨f, hf, x, e, he, rfl⟩
      exact Submodule.subset_span ⟨a * f, mul_mem ha hf, x, e, he, by simp only [mul_assoc]⟩
    · rintro _ ⟨y, rfl⟩ u hu
      refine mul_mem_of_span hu ?_
      rintro _ ⟨f, hf, x, e, he, rfl⟩
      exact Submodule.subset_span ⟨f, hf, y + x, e, he, by
        rw [smul_add, ← K_mul_K, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          Subalgebra.mem_center_iff.1 hf.2]⟩
  intro u hu
  have h1 : u ∈ T := by
    have h := hT hu 1 (Submodule.subset_span ⟨1, one_mem _, 0, 1, one_mem _, by
      rw [smul_zero, K_zero, mul_one, mul_one]⟩)
    rwa [mul_one] at h
  refine Submodule.span_le.2 ?_ h1
  rintro _ ⟨f, hf, x, e, he, rfl⟩
  refine mul_mul_mem (hF.ge hf) (hE.ge he) ?_
  rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
  exact Submodule.subset_span ⟨(n, orderOf q • x, m), ⟨hn, ⟨x, rfl⟩, hm⟩, rfl⟩

/-- **The even part of the `l`-centre.** -/
theorem powerPart_inf_evenPart_le (hq : G.IsFrobeniusOrder q) (hw : G.cartan.IsLongestWord w) :
    powerPart G q ⊓ evenPart G q ≤ Algebra.adjoin ℂ (Set.range (lowerPower G q w) ∪
      Set.range (raisePower G q w) ∪
        Set.range fun x => K ℂ G.weightDatum q (2 • orderOf q • x)) := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have hg := Uq.isGoodValue_of_isPrimitiveRoot G.isFiniteType hq.one_lt hq.odd hq.coprime hζ
  have hE := Uq.span_specE_powers G.isFiniteType hw hq.one_lt hq.odd hq.coprime hζ G.weightDatum
    (injective_rootSum_weightDatum G)
  have heven : evenPart G q ≤ leftOrder (parityPart ℂ G.weightDatum q 0) := by
    refine Algebra.adjoin_le ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨x, rfl⟩) u hu
    · exact F_mul_mem hu i
    · have h := E_mul_mem hg (K_mul_mem hu (-G.root i) 0) i
      have h0 : -G.root i + G.weightDatum.root i = 0 := neg_add_cancel (G.root i)
      rwa [smul_zero, add_zero, zero_add, h0, ← mul_assoc] at h
    · have h := K_mul_mem hu (2 • x) (-x)
      rwa [zero_add, smul_neg, add_neg_cancel] at h
  rintro u ⟨hu, hu'⟩
  have h1 := powerPart_le hq hw hu
  have h2 : u ∈ parityPart ℂ G.weightDatum q 0 := by
    have h := heven hu' 1 (Submodule.subset_span ⟨[], [], 0, 0, by simp, by simp [K_zero]⟩)
    rwa [mul_one] at h
  have h3 := parityPart_zero_le G.isFiniteType hw hg h2
  obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h1
  obtain ⟨c', hc', h4⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h3
  obtain rfl : c' = c := Uq.linearIndependent_specF_mul_K_mul_specE G.isFiniteType hw hg
    G.weightDatum (injective_rootSum_weightDatum G) h4
  rw [Finsupp.linearCombination_apply]
  refine sum_mem fun p hp => Subalgebra.smul_mem _ ?_ _
  obtain ⟨ha, ⟨x, hx⟩, hb⟩ := hc hp
  obtain ⟨z, hz⟩ := hc' hp
  obtain ⟨a, y, b⟩ := p
  choose a' ha' using ha
  choose b' hb' using hb
  obtain rfl : a = orderOf q • a' := funext ha'
  obtain rfl : b = orderOf q • b' := funext hb'
  obtain rfl : y = orderOf q • x := hx
  obtain ⟨m, hm⟩ := hq.odd
  -- half of the weight
  set ν := Uq.rootSum G.weightDatum (G.cartan.wordWeight w b') with hν
  have h5 : Uq.rootSum G.weightDatum (G.cartan.wordWeight w (orderOf q • b')) = orderOf q • ν := by
    rw [map_nsmul, map_nsmul]
  have h6 : orderOf q • (x + ν) = 2 • z := by
    rw [smul_add, ← h5]
    exact hz
  have h7 : x + ν = 2 • (z - m • (x + ν)) := by
    rw [hm, add_smul, one_smul, mul_smul] at h6
    rw [smul_sub, ← h6, add_sub_cancel_left]
  set t := z - m • (x + ν)
  have he : ofRootLattice G.weightDatum (Uq.specE G.cartan q w (orderOf q • b')) ∈
      Subalgebra.center ℂ (Uq.latticeSpecialization ℂ G.weightDatum q) :=
    (hE.le (Submodule.subset_span ⟨_, fun r => dvd_mul_right _ _, rfl⟩)).2
  have h8 : K ℂ G.weightDatum q (orderOf q • x) =
      K ℂ G.weightDatum q (2 • orderOf q • t) * K ℂ G.weightDatum q (-(orderOf q • ν)) := by
    rw [K_mul_K, smul_comm, ← h7, smul_add, add_neg_cancel_right]
  have h9 : rootMonomial ℂ G.weightDatum q w (orderOf q • a', orderOf q • x, orderOf q • b') =
      lowerPower G q w a' * K ℂ G.weightDatum q (2 • orderOf q • t) * raisePower G q w b' := by
    rw [rootMonomial, lowerPower, raisePower, ← Subalgebra.mem_center_iff.1 he, h5, h8]
    simp only [mul_assoc]
  rw [h9]
  exact mul_mem (mul_mem (Algebra.subset_adjoin (.inl (.inl ⟨_, rfl⟩)))
    (Algebra.subset_adjoin (.inr ⟨t, rfl⟩))) (Algebra.subset_adjoin (.inl (.inr ⟨_, rfl⟩)))

end Reductive

end StatementNotions.GenusOne

end
