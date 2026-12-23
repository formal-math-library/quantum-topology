/-
Lattices in finite-dimensional modules of Lusztig's integral form at generic parameter.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.FractionKernel
import Canon.Lemmas.QuantumGroup.RestrictedCommutation
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.StandardForms.SkeinBaseChange.Algebra.Saturation

/-!
# Stable lattices

A finite-dimensional module over a field of the integral form, whose parameter comes from a
subring `k`, contains a finitely generated `k`-submodule which spans it and is stable under all
divided powers and under the projections on the weight spaces: the span of the words in the
lowering operators applied to words in the raising operators applied to homogeneous vectors.

## Main results

* `StandardForms.SkeinBaseChange.exists_stable_span`.
-/

universe u

open QuantumGroup Submodule

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- A combination of the simple roots with coefficients of one sign vanishes only if they do. -/
theorem eq_zero_of_sum_root_eq_zero (c : I → ℤ) (h : ∑ j, c j • G.root j = 0) : c = 0 := by
  apply G.isFiniteType.toWeight_injective
  funext i
  rw [CartanDatum.toWeight_apply, CartanDatum.toWeight_zero, Pi.zero_apply]
  have h2 := congrArg (G.coroot i) h
  rw [map_sum, map_zero] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, G.coroot_root, smul_eq_mul]

/-- `y` is `x` plus a combination of the simple roots with natural coefficients, each times the
sign `s`. -/
def IsShift (G : ReductiveDatum I Λ) (s : ℤ) (x y : Λ) : Prop :=
  ∃ c : I → ℕ, y = x + ∑ j, (s * c j) • G.root j

/-- Nothing is strictly beyond itself. -/
theorem IsShift.not_strict {s : ℤ} (hs : s ≠ 0) {x y : Λ} {i : I} {r : ℕ} (hr : r ≠ 0)
    (h : IsShift G s x y) : y + (s * r) • G.root i ≠ x := by
  classical
  obtain ⟨c, rfl⟩ := h
  intro he
  have h0 := eq_zero_of_sum_root_eq_zero (G := G)
    (fun j => s * (c j + if j = i then (r : ℤ) else 0)) (by
      have he' : ∑ j, (s * c j) • G.root j + (s * r) • G.root i = 0 := by
        rwa [add_assoc, add_eq_left] at he
      rw [← he']
      simp only [mul_add, add_smul, Finset.sum_add_distrib, mul_ite, mul_zero, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true])
  have h1 := congrFun h0 i
  simp [hs] at h1
  omega

/-- A step in the direction of the sign keeps and strictly shortens the part of a finite set of
weights beyond a weight. -/
theorem card_filter_isShift_lt
    (S : Finset Λ) (s : ℤ) [DecidableRel (IsShift G s)] (hs : s ≠ 0) {x : Λ} (hx : x ∈ S) (i : I)
    {r : ℕ} (hr : r ≠ 0) :
    (S.filter (IsShift G s (x + (s * r) • G.root i))).card < (S.filter (IsShift G s x)).card := by
  classical
  refine Finset.card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hy ⊢
    obtain ⟨hy, c, rfl⟩ := hy
    refine ⟨hy, c + Pi.single i r, ?_⟩
    simp only [Pi.add_apply, Nat.cast_add, mul_add, add_smul, Finset.sum_add_distrib, Pi.single_apply]
    simp [mul_ite, ite_smul, Finset.sum_ite_eq', add_assoc, add_comm ((s * (r : ℤ)) • G.root i)]
  · have hmem : x ∈ S.filter (IsShift G s x) :=
      Finset.mem_filter.2 ⟨hx, 0, by simp⟩
    have hx' := (Finset.mem_filter.1 (hsub hmem)).2
    obtain ⟨c, hc⟩ := hx'
    exact (IsShift.not_strict hs hr (x := x) ⟨c, rfl⟩ (by rw [add_right_comm]; exact hc.symm))

section Words

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V] {A : Type*}

/-- The span of the words in a family of operators applied to a set of vectors. -/
def wordSpan (op : A → V →ₗ[k] V) (s : Set V) : Submodule k V :=
  span k (Set.range fun p : List A × s => p.1.foldr (fun a v => op a v) p.2.1)

/-- The vectors lie in the span of the words. -/
theorem subset_wordSpan (op : A → V →ₗ[k] V) (s : Set V) : s ⊆ wordSpan op s :=
  fun v hv => subset_span ⟨([], ⟨v, hv⟩), rfl⟩

/-- The span of the words is stable under each operator. -/
theorem apply_mem_wordSpan (op : A → V →ₗ[k] V) (s : Set V) (a : A) {v : V}
    (hv : v ∈ wordSpan op s) : op a v ∈ wordSpan op s := by
  refine (span_le (p := (wordSpan op s).comap (op a))).2 ?_ hv
  rintro _ ⟨⟨l, b⟩, rfl⟩
  exact subset_span ⟨(a :: l, b), rfl⟩

/-- A submodule that contains the vectors and is stable under the operators contains the span
of the words. -/
theorem wordSpan_le {op : A → V →ₗ[k] V} {s : Set V} {Q : Submodule k V} (hs : s ⊆ Q)
    (hop : ∀ a, ∀ v ∈ Q, op a v ∈ Q) : wordSpan op s ≤ Q := by
  refine span_le.2 ?_
  rintro _ ⟨⟨l, b⟩, rfl⟩
  induction l with
  | nil => exact hs b.2
  | cons a l ih => exact hop a _ ih

/-- If a bound on a natural measure of the degree falls at each step, the span of the words on
finitely many homogeneous vectors is finitely generated. -/
theorem fg_wordSpan [Finite A] {L : Type*} (wt : L → Submodule k V) (shift : A → L → L)
    (op : A → V →ₗ[k] V) (hop : ∀ a x, ∀ v ∈ wt x, op a v ∈ wt (shift a x))
    (f : L → ℕ) (hf : ∀ a x, ∀ v ∈ wt x, op a v ≠ 0 → f (shift a x) < f x)
    (s : Set V) (hs : s.Finite) (hhom : ∀ v ∈ s, ∃ x, v ∈ wt x) : (wordSpan op s).FG := by
  classical
  cases nonempty_fintype A
  choose deg hdeg using fun v : s => hhom v v.2
  have hbound : ∀ (l : List A) (b : s), l.foldr (fun a v => op a v) b.1 = 0 ∨
      ∃ x, l.foldr (fun a v => op a v) b.1 ∈ wt x ∧ f x + l.length ≤ f (deg b) := by
    intro l b
    induction l with
    | nil => exact Or.inr ⟨deg b, hdeg b, le_rfl⟩
    | cons a l ih =>
      by_cases h : (a :: l).foldr (fun a v => op a v) b.1 = 0
      · exact Or.inl h
      refine Or.inr ?_
      rcases ih with h0 | ⟨x, hx, hle⟩
      · exact absurd (by rw [List.foldr_cons, h0, map_zero]) h
      · refine ⟨shift a x, hop a x _ hx, ?_⟩
        have := hf a x _ hx h
        simp only [List.length_cons]
        omega
  have := hs.fintype
  let N := ∑ b : s, f (deg b)
  let t := (fun p : List A × s => p.1.foldr (fun a v => op a v) p.2.1) ''
    {p | p.1.length ≤ N}
  have ht : t.Finite := (((List.finite_length_le A N).prod Set.finite_univ).subset
    (fun p hp => ⟨hp, Set.mem_univ _⟩)).image _
  refine fg_def.2 ⟨t, ht, le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.2 ?_)⟩
  rintro _ ⟨⟨l, b⟩, rfl⟩
  rcases hbound l b with h0 | ⟨x, -, hle⟩
  · show List.foldr _ _ l ∈ span k t
    rw [h0]
    exact zero_mem _
  · refine subset_span ⟨(l, b), ?_, rfl⟩
    exact (Nat.le_add_left _ _).trans (hle.trans
      (Finset.single_le_sum (fun b _ => Nat.zero_le (f (deg b))) (Finset.mem_univ b)))

end Words

variable {k : Type*} [CommRing k] {F : Type u} [Field F] [Algebra k F] {q : kˣ} {qF : Fˣ}
  (hq : Units.map (algebraMap k F : k →* F) q = qF) (Y : LusztigRep G F qF)
  [Module k Y.V] [IsScalarTower k F Y.V]

include hq in
/-- A finite-dimensional module has a finitely generated submodule over the subring which spans
it and is stable under the divided powers and the projections on the weight spaces. -/
theorem exists_stable_span [Module.Finite F Y.V] :
    ∃ M : Submodule k Y.V, M.FG ∧ span F (M : Set Y.V) = ⊤ ∧
      (∀ x, ∀ v ∈ M, Y.proj x v ∈ M) ∧
      (∀ i r, ∀ v ∈ M, Y.ρ (RestrictedUq.E G.latticeDatum F qF i r) v ∈ M) ∧
      ∀ i r, ∀ v ∈ M, Y.ρ (RestrictedUq.F G.latticeDatum F qF i r) v ∈ M := by
  classical
  obtain ⟨S, hS⟩ := Y.exists_finset_weight
  have hsupp : ∀ (x : Λ) (v : Y.V), v ∈ Y.weight x → v ≠ 0 → x ∈ S := fun x v hv h0 => by
    by_contra hx
    refine h0 ?_
    rw [← Y.proj_of_mem hv]
    conv_lhs => rw [← LinearMap.id_apply (R := F) v, ← Y.sum_proj hS, LinearMap.sum_apply, map_sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    exact Y.proj_of_mem_of_ne (Y.proj_mem y v) fun h => hx (h ▸ hy)
  obtain ⟨RE, hRE⟩ := (Set.finite_iUnion fun i => Y.finite_rho_E i).bddAbove
  obtain ⟨RF, hRF⟩ := (Set.finite_iUnion fun i => Y.finite_rho_F i).bddAbove
  let opE : I × Fin RE → Y.V →ₗ[k] Y.V := fun a =>
    (Y.ρ (RestrictedUq.E G.latticeDatum F qF a.1 (a.2 + 1))).restrictScalars k
  let opF : I × Fin RF → Y.V →ₗ[k] Y.V := fun a =>
    (Y.ρ (RestrictedUq.F G.latticeDatum F qF a.1 (a.2 + 1))).restrictScalars k
  let wt : Λ → Submodule k Y.V := fun x => (Y.weight x).restrictScalars k
  let b := Module.finBasis F Y.V
  let gen : Set Y.V := (fun p : Λ × Fin (Module.finrank F Y.V) => Y.proj p.1 (b p.2)) ''
    ((S : Set Λ) ×ˢ Set.univ)
  let P := wordSpan opE gen
  have hPfg : P.FG := fg_wordSpan wt (fun a x => x + ((1 : ℤ) * (a.2.val + 1 : ℕ)) • G.root a.1)
    opE (fun a x v hv => by
      show _ ∈ Y.weight _
      rw [one_mul, natCast_zsmul]
      exact Y.E_mem a.1 _ x v hv)
    (fun x => (S.filter (IsShift G 1 x)).card)
    (fun a x v hv h => card_filter_isShift_lt S 1 one_ne_zero
      (hsupp x v hv fun h0 => h (by rw [h0, map_zero])) a.1 (Nat.succ_ne_zero _))
    gen ((S.finite_toSet.prod Set.finite_univ).image _)
    (by rintro _ ⟨p, -, rfl⟩; exact ⟨p.1, Y.proj_mem _ _⟩)
  obtain ⟨tP, htP⟩ := hPfg
  let gen' : Set Y.V := (fun p : Λ × Y.V => Y.proj p.1 p.2) '' ((S : Set Λ) ×ˢ (tP : Set Y.V))
  let M := wordSpan opF gen'
  have hMfg : M.FG := fg_wordSpan wt (fun a x => x + ((-1 : ℤ) * (a.2.val + 1 : ℕ)) • G.root a.1)
    opF (fun a x v hv => by
      show _ ∈ Y.weight _
      rw [neg_one_mul, neg_smul, natCast_zsmul, ← sub_eq_add_neg]
      exact Y.F_mem a.1 _ x v hv)
    (fun x => (S.filter (IsShift G (-1) x)).card)
    (fun a x v hv h => card_filter_isShift_lt S (-1) (by decide)
      (hsupp x v hv fun h0 => h (by rw [h0, map_zero])) a.1 (Nat.succ_ne_zero _))
    gen' ((S.finite_toSet.prod tP.finite_toSet).image _)
    (by rintro _ ⟨p, -, rfl⟩; exact ⟨p.1, Y.proj_mem _ _⟩)
  -- all divided powers keep a submodule kept by the first ones
  have hallE : ∀ (Q : Submodule k Y.V), (∀ a, ∀ v ∈ Q, opE a v ∈ Q) → ∀ i r, ∀ v ∈ Q,
      Y.ρ (RestrictedUq.E G.latticeDatum F qF i r) v ∈ Q := fun Q hQ i r v hv => by
    rcases r with _ | r
    · rw [RestrictedUq.E_zero, map_one]
      exact hv
    · by_cases hr : r < RE
      · exact hQ (i, ⟨r, hr⟩) v hv
      · have h0 : Y.ρ (RestrictedUq.E G.latticeDatum F qF i (r + 1)) = 0 := by
          by_contra h
          exact hr (hRE (Set.mem_iUnion.2 ⟨i, h⟩))
        rw [h0]
        exact zero_mem _
  have hallF : ∀ i r, ∀ v ∈ M, Y.ρ (RestrictedUq.F G.latticeDatum F qF i r) v ∈ M :=
    fun i r v hv => by
    rcases r with _ | r
    · rw [RestrictedUq.F_zero, map_one]
      exact hv
    · by_cases hr : r < RF
      · exact apply_mem_wordSpan opF gen' (i, ⟨r, hr⟩) hv
      · have h0 : Y.ρ (RestrictedUq.F G.latticeDatum F qF i (r + 1)) = 0 := by
          by_contra h
          exact hr (hRF (Set.mem_iUnion.2 ⟨i, h⟩))
        rw [h0]
        exact zero_mem _
  have hsum : ∀ v, ∑ x ∈ S, Y.proj x v = v := fun v => by
    rw [← LinearMap.sum_apply, Y.sum_proj hS, LinearMap.id_apply]
  have hPproj : ∀ x, ∀ v ∈ P, Y.proj x v ∈ P := fun x v hv => by
    refine (span_le (p := P.comap ((Y.proj x).restrictScalars k))).2 ?_ hv
    rintro _ ⟨⟨l, g⟩, rfl⟩
    have hhom : ∀ l : List (I × Fin RE), ∃ y, l.foldr (fun a v => opE a v) g.1 ∈ wt y := by
      intro l
      induction l with
      | nil =>
        obtain ⟨p, -, hp⟩ := g.2
        exact ⟨p.1, hp ▸ Y.proj_mem _ _⟩
      | cons a l ih =>
        obtain ⟨y, hy⟩ := ih
        exact ⟨_, Y.E_mem a.1 _ y _ hy⟩
    obtain ⟨y, hy⟩ := hhom l
    show Y.proj x _ ∈ P
    by_cases hxy : y = x
    · subst hxy
      rw [Y.proj_of_mem hy]
      exact subset_span ⟨(l, g), rfl⟩
    · rw [Y.proj_of_mem_of_ne hy hxy]
      exact zero_mem _
  have hgen'P : gen' ⊆ P := by
    rintro _ ⟨p, hp, rfl⟩
    exact hPproj _ _ (htP ▸ subset_span hp.2)
  have hPM : P ≤ M := fun v hv => by
    rw [← hsum v]
    refine sum_mem fun x hx => ?_
    rw [← htP] at hv
    refine (span_le (p := M.comap ((Y.proj x).restrictScalars k))).2 (fun w hw => ?_) hv
    exact subset_wordSpan opF gen' ⟨(x, w), ⟨hx, hw⟩, rfl⟩
  have hMproj : ∀ x, ∀ v ∈ M, Y.proj x v ∈ M := fun x v hv => by
    refine (span_le (p := M.comap ((Y.proj x).restrictScalars k))).2 ?_ hv
    rintro _ ⟨⟨l, g⟩, rfl⟩
    have hhom : ∀ l : List (I × Fin RF), ∃ y, l.foldr (fun a v => opF a v) g.1 ∈ wt y := by
      intro l
      induction l with
      | nil =>
        obtain ⟨p, -, hp⟩ := g.2
        exact ⟨p.1, hp ▸ Y.proj_mem _ _⟩
      | cons a l ih =>
        obtain ⟨y, hy⟩ := ih
        exact ⟨_, Y.F_mem a.1 _ y _ hy⟩
    obtain ⟨y, hy⟩ := hhom l
    show Y.proj x _ ∈ M
    by_cases hxy : y = x
    · subst hxy
      rw [Y.proj_of_mem hy]
      exact subset_span ⟨(l, g), rfl⟩
    · rw [Y.proj_of_mem_of_ne hy hxy]
      exact zero_mem _
  have hbin : ∀ i c t, ∀ v ∈ M,
      Y.ρ (RestrictedUq.kBinomial G.latticeDatum F qF i c t) v ∈ M := fun i c t v hv => by
    rw [← hsum v, map_sum]
    refine sum_mem fun x _ => ?_
    rw [Y.kBinomial_apply i c t x _ (Y.proj_mem x v)]
    have : qF ^ G.cartan.d i = Units.map (algebraMap k F : k →* F) (q ^ G.cartan.d i) := by
      rw [map_pow, hq]
    rw [this, ← map_qBinomialInt (algebraMap k F), algebraMap_smul]
    exact M.smul_mem _ (hMproj x v hv)
  have hE : ∀ (i : I) (r : ℕ), ∀ v ∈ M, Y.ρ (RestrictedUq.E G.latticeDatum F qF i r) v ∈ M := by
    suffices h : ∀ v ∈ M, ∀ (i : I) (r : ℕ),
        Y.ρ (RestrictedUq.E G.latticeDatum F qF i r) v ∈ M from fun i r v hv => h v hv i r
    let Q : Submodule k Y.V := ⨅ (i : I) (r : ℕ),
      M.comap ((Y.ρ (RestrictedUq.E G.latticeDatum F qF i r)).restrictScalars k)
    suffices hQ : M ≤ M ⊓ Q from fun v hv i r =>
      mem_iInf _ |>.1 (mem_iInf _ |>.1 (hQ hv).2 i) r
    refine wordSpan_le (fun g hg => ⟨subset_wordSpan _ _ hg, ?_⟩) fun a v hv => ⟨?_, ?_⟩
    · simp only [Q, SetLike.mem_coe, mem_iInf, mem_comap]
      exact fun i r => hPM (hallE P (fun a _ h => apply_mem_wordSpan opE gen a h) i r _
        (hgen'P hg))
    · exact apply_mem_wordSpan opF gen' a hv.1
    · have hv' : ∀ (i : I) (r : ℕ),
          Y.ρ (RestrictedUq.E G.latticeDatum F qF i r) v ∈ M := fun i r =>
        mem_iInf _ |>.1 (mem_iInf _ |>.1 hv.2 i) r
      simp only [Q, SetLike.mem_coe, mem_iInf, mem_comap, LinearMap.restrictScalars_apply]
      intro i r
      show Y.ρ _ (Y.ρ _ v) ∈ M
      rw [← Module.End.mul_apply, ← map_mul]
      by_cases hi : i = a.1
      · subst hi
        rw [RestrictedUq.E_mul_F, map_sum, LinearMap.sum_apply]
        refine sum_mem fun t _ => ?_
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
        exact hallF _ _ _ (hbin _ _ _ _ (hv' _ _))
      · rw [(RestrictedUq.commute_E_F G.latticeDatum F qF hi r _).eq, map_mul,
          Module.End.mul_apply]
        exact hallF _ _ _ (hv' _ _)
  refine ⟨M, hMfg, eq_top_iff.2 ?_, hMproj, hE, hallF⟩
  rw [← b.span_eq, span_le]
  rintro _ ⟨j, rfl⟩
  rw [← hsum (b j)]
  refine sum_mem fun x hx => subset_span (hPM (subset_wordSpan opE gen ?_))
  exact ⟨(x, j), ⟨hx, Set.mem_univ _⟩, rfl⟩

end StandardForms.SkeinBaseChange
