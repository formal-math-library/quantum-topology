import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Polarisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Regular

/-!
# Crystal bases from word vectors

When the classes of the vectors `f i₁ (⋯ (f iₖ x₀))` form a basis of `L/qL` on which each `e i`
shortens the words and inverts `f i`, they form a crystal basis with respect to any independent
family of subspaces containing the words, and the only crystal basis containing the class of
`x₀`.
-/

noncomputable section

namespace Canon.CrystalLattice

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]

section wordVectors

variable {ι κ : Type*} {e f : ι → M →ₗ[RatFunc ℚ] M} {x₀ : M}

lemma exists_pow_smul_mem {L : Submodule regularAtZero M} (hL : IsLattice L) (y : M) :
    ∃ k : ℕ, (RatFunc.X : RatFunc ℚ) ^ k • y ∈ L := by
  induction y using hL.2.inductionOn with
  | zero => exact ⟨0, by simp⟩
  | tmul m => exact ⟨0, by simp⟩
  | smul c y hy =>
    obtain ⟨k, hk⟩ := hy
    obtain ⟨l, hl⟩ := exists_X_pow_mul_mem c
    refine ⟨l + k, ?_⟩
    rw [pow_add, smul_smul, mul_right_comm, ← smul_smul]
    exact L.smul_mem ⟨_, hl⟩ hk
  | add y z hy hz =>
    obtain ⟨k, hk⟩ := hy
    obtain ⟨l, hl⟩ := hz
    refine ⟨l + k, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [pow_add, ← smul_smul]
      exact L.smul_mem ⟨_, pow_mem X_mem_regularAtZero l⟩ hk
    · rw [pow_add, mul_comm, ← smul_smul]
      exact L.smul_mem ⟨_, pow_mem X_mem_regularAtZero k⟩ hl

lemma foldr_mem_of_map_mem {L : Submodule regularAtZero M} (hf : ∀ i, ∀ x ∈ L, f i x ∈ L)
    (hx₀ : x₀ ∈ L) (w : List ι) : w.foldr (fun i => f i) x₀ ∈ L := by
  induction w with
  | nil => exact hx₀
  | cons i w ih => exact hf i _ ih

lemma map_mem_wordLattice (i : ι) : ∀ x ∈ wordLattice f x₀, f i x ∈ wordLattice f x₀ :=
  Submodule.span_le (p := (wordLattice f x₀).comap ((f i).restrictScalars regularAtZero)).2
    (by rintro _ ⟨w, rfl⟩; exact foldr_mem_wordLattice f x₀ (i :: w))

/-- Every `e i` carries a word vector to a shorter one, or to zero, modulo `qL`. -/
def IsShortening (e f : ι → M →ₗ[RatFunc ℚ] M) (x₀ : M) : Prop :=
  ∀ i (w : List ι), e i (w.foldr (fun j => f j) x₀) ∈ qMul (wordLattice f x₀) ∨
    ∃ v : List ι, v.length < w.length ∧
      e i (w.foldr (fun j => f j) x₀) - v.foldr (fun j => f j) x₀ ∈ qMul (wordLattice f x₀)

/-- On word vectors outside `qL`, `f i b = b'` exactly when `e i b' = b`, modulo `qL`. -/
def IsPairing (e f : ι → M →ₗ[RatFunc ℚ] M) (x₀ : M) : Prop :=
  ∀ i (w v : List ι), w.foldr (fun j => f j) x₀ ∉ qMul (wordLattice f x₀) →
    v.foldr (fun j => f j) x₀ ∉ qMul (wordLattice f x₀) →
    (f i (w.foldr (fun j => f j) x₀) - v.foldr (fun j => f j) x₀ ∈ qMul (wordLattice f x₀) ↔
      e i (v.foldr (fun j => f j) x₀) - w.foldr (fun j => f j) x₀ ∈ qMul (wordLattice f x₀))

lemma IsShortening.map_mem (he : IsShortening e f x₀) (i : ι) :
    ∀ x ∈ wordLattice f x₀, e i x ∈ wordLattice f x₀ :=
  Submodule.span_le (p := (wordLattice f x₀).comap ((e i).restrictScalars regularAtZero)).2
    (by
      rintro _ ⟨w, rfl⟩
      change e i (w.foldr (fun j => f j) x₀) ∈ wordLattice f x₀
      rcases he i w with h | ⟨v, -, h⟩
      · exact qMul_le _ h
      · simpa using add_mem (qMul_le _ h) (foldr_mem_wordLattice f x₀ v))

/-- The crystal basis spanned by the word vectors, for any independent family of subspaces that
contain them. -/
theorem isCrystalBasis_wordLattice {W : κ → Submodule (RatFunc ℚ) M} (g : List ι → κ)
    (hW : iSupIndep W) (hg : ∀ w, w.foldr (fun j => f j) x₀ ∈ W (g w))
    (hL : IsLattice (wordLattice f x₀)) (hB : IsReductionBasis (wordClasses f x₀))
    (he : IsShortening e f x₀) (hfe : IsPairing e f x₀) :
    IsCrystalBasis W e f (wordLattice f x₀) (wordClasses f x₀) where
  lattice := hL
  basis := hB
  weight := by
    refine ⟨fun μ => ?_, le_antisymm (iSup_le fun μ => inf_le_left) ?_, ?_⟩
    · refine Submodule.disjoint_def.2 fun x hx hx' => ?_
      refine Submodule.disjoint_def.1 (hW μ) x hx.2 ?_
      refine (show (⨆ ν, ⨆ (_ : ν ≠ μ), wordLattice f x₀ ⊓
          (W ν).restrictScalars regularAtZero) ≤
          (⨆ ν, ⨆ (_ : ν ≠ μ), W ν).restrictScalars regularAtZero from ?_) hx'
      exact iSup₂_le fun ν hν => inf_le_right.trans fun y hy =>
        (le_iSup₂ (f := fun ν (_ : ν ≠ μ) => W ν) ν hν) hy
    · exact Submodule.span_le.2 (by
        rintro _ ⟨w, rfl⟩
        exact Submodule.mem_iSup_of_mem (g w) ⟨foldr_mem_wordLattice f x₀ w, hg w⟩)
    · rintro b ⟨-, w, rfl⟩
      exact ⟨g w, ⟨_, foldr_mem_wordLattice f x₀ w⟩, hg w, rfl⟩
  e_mem := he.map_mem
  f_mem := map_mem_wordLattice
  e_reduction := by
    rintro i _ ⟨-, w, rfl⟩
    rw [reductionMap_reduce]
    refine Set.mem_insert_iff.2 (Classical.or_iff_not_imp_left.2 fun h0 => ⟨h0, ?_⟩)
    rcases he i w with h | ⟨v, -, h⟩
    · exact absurd ((reduce_eq_zero_iff).2 h) h0
    · exact ⟨v, ((Submodule.Quotient.eq _).2
        ((Submodule.Quotient.mk_eq_zero _).1 ((reduce_eq_zero_iff (v := ⟨_, he.map_mem i _
          (foldr_mem_wordLattice f x₀ w)⟩ - ⟨_, foldr_mem_wordLattice f x₀ v⟩)).2 h))).symm⟩
  f_reduction := by
    rintro i _ ⟨-, w, rfl⟩
    rw [reductionMap_reduce]
    exact Set.mem_insert_iff.2 (Classical.or_iff_not_imp_left.2 fun h0 => ⟨h0, i :: w, rfl⟩)
  f_eq_iff := by
    rintro i _ ⟨hw, w, rfl⟩ _ ⟨hv, v, rfl⟩
    have hsub : ∀ x y : wordLattice f x₀,
        reduce x = reduce y ↔ (x : M) - y ∈ qMul (wordLattice f x₀) := fun x y => by
      rw [← AddSubgroupClass.coe_sub, ← reduce_eq_zero_iff, reduce, reduce, reduce,
        Submodule.Quotient.mk_sub, sub_eq_zero]
    rw [reductionMap_reduce, reductionMap_reduce, hsub, hsub]
    exact hfe i w v (fun h => hw ((reduce_eq_zero_iff).2 h))
      (fun h => hv ((reduce_eq_zero_iff).2 h))

lemma zero_notMem_of_isReductionBasis {L : Submodule regularAtZero M} {B : Set (Reduction L)}
    (hB : IsReductionBasis B) : (0 : Reduction L) ∉ B := fun h => by
  obtain ⟨c, -, huniq⟩ := hB 0
  have h0 := huniq 0 ⟨by simp, by simp⟩
  have h1 := huniq (Finsupp.single 0 1) ⟨by
    simpa [Finsupp.support_single _ (one_ne_zero (α := ℚ))] using h, by simp⟩
  exact Finsupp.single_ne_zero.2 (one_ne_zero (α := ℚ)) (h1.trans h0.symm)

variable {L' : Submodule regularAtZero M}

/-- A combination of word vectors with distinct classes lies in `qL'` only if it is zero. -/
private lemma coeff_eq_zero (he : IsShortening e f x₀) (hfe : IsPairing e f x₀)
    (hle : wordLattice f x₀ ≤ L') (heL : ∀ i, ∀ x ∈ L', e i x ∈ L')
    (hne : (RatFunc.X : RatFunc ℚ)⁻¹ • x₀ ∉ L') (n : ℕ) :
    ∀ s : Finset (List ι), (∀ w ∈ s, w.length ≤ n) →
      (∀ w ∈ s, w.foldr (fun j => f j) x₀ ∉ qMul (wordLattice f x₀)) →
      (∀ w ∈ s, ∀ v ∈ s, w.foldr (fun j => f j) x₀ - v.foldr (fun j => f j) x₀ ∈
        qMul (wordLattice f x₀) → w = v) →
      ∀ c : List ι → ℚ,
        (∑ w ∈ s, algebraMap ℚ regularAtZero (c w) • w.foldr (fun j => f j) x₀) ∈ qMul L' →
        ∀ w ∈ s, c w = 0 := by
  classical
  have hscalar : ∀ (a : ℚ), algebraMap ℚ regularAtZero a • x₀ ∈ qMul L' → a = 0 := by
    intro a ha
    by_contra h0
    refine hne ?_
    rw [← mem_qMul]
    have := (qMul L').smul_mem (algebraMap ℚ regularAtZero a⁻¹) ha
    rwa [smul_smul, ← map_mul, inv_mul_cancel₀ h0, map_one, one_smul] at this
  induction n with
  | zero =>
    intro s hlen _ _ c hc w hw
    have hs : s = {[]} := Finset.eq_singleton_iff_unique_mem.2
      ⟨by simpa [List.length_eq_zero_iff.1 (Nat.le_zero.1 (hlen w hw))] using hw,
        fun v hv => List.length_eq_zero_iff.1 (Nat.le_zero.1 (hlen v hv))⟩
    subst hs
    obtain rfl := Finset.mem_singleton.1 hw
    exact hscalar _ (by simpa using hc)
  | succ n ih =>
    intro s hlen hns hinj c hc
    have hcons : ∀ i v, i :: v ∈ s → c (i :: v) = 0 := by
      intro i v hmem
      set P : List ι → List ι → Prop := fun w u => u.length < w.length ∧
        e i (w.foldr (fun j => f j) x₀) - u.foldr (fun j => f j) x₀ ∈ qMul (wordLattice f x₀)
      have hP : ∀ w, e i (w.foldr (fun j => f j) x₀) ∉ qMul (wordLattice f x₀) → ∃ u, P w u :=
        fun w h => (he i w).resolve_left h
      let u : List ι → List ι := fun w => if h : ∃ u, P w u then h.choose else []
      have hu : ∀ w, e i (w.foldr (fun j => f j) x₀) ∉ qMul (wordLattice f x₀) → P w (u w) :=
        fun w h => by
          simp only [u, dif_pos (hP w h)]
          exact (hP w h).choose_spec
      set t := s.filter fun w => e i (w.foldr (fun j => f j) x₀) ∉ qMul (wordLattice f x₀)
        with ht
      have hnu : ∀ w ∈ t, (u w).foldr (fun j => f j) x₀ ∉ qMul (wordLattice f x₀) :=
        fun w hw h => (Finset.mem_filter.1 hw).2 (by
          simpa using add_mem (hu w (Finset.mem_filter.1 hw).2).2 h)
      have hback : ∀ w ∈ t, f i ((u w).foldr (fun j => f j) x₀) - w.foldr (fun j => f j) x₀ ∈
          qMul (wordLattice f x₀) := fun w hw =>
        (hfe i _ _ (hnu w hw) (hns w (Finset.mem_filter.1 hw).1)).2
          (hu w (Finset.mem_filter.1 hw).2).2
      have hcl : ∀ w ∈ t, ∀ w' ∈ t, (u w).foldr (fun j => f j) x₀ -
          (u w').foldr (fun j => f j) x₀ ∈ qMul (wordLattice f x₀) → w = w' := by
        intro w hw w' hw' h
        refine hinj w (Finset.mem_filter.1 hw).1 w' (Finset.mem_filter.1 hw').1 ?_
        have h1 := map_mem_qMul _ (map_mem_wordLattice (f := f) (x₀ := x₀) i) h
        rw [map_sub] at h1
        have := add_mem (sub_mem h1 (hback w hw)) (hback w' hw')
        simpa using this
      have hinju : Set.InjOn u t := fun w hw w' hw' h => hcl w hw w' hw' (by simp [h])
      let c' : List ι → ℚ := fun z => if h : ∃ w ∈ t, u w = z then c h.choose else 0
      have hc' : ∀ w ∈ t, c' (u w) = c w := fun w hw => by
        have h : ∃ w' ∈ t, u w' = u w := ⟨w, hw, rfl⟩
        simp only [c', dif_pos h]
        rw [hinju h.choose_spec.1 hw h.choose_spec.2]
      have himg : (∑ z ∈ t.image u,
          algebraMap ℚ regularAtZero (c' z) • z.foldr (fun j => f j) x₀) ∈ qMul L' := by
        have h1 := map_mem_qMul _ (heL i) hc
        rw [map_sum] at h1
        simp only [LinearMap.map_smul_of_tower] at h1
        rw [← Finset.sum_filter_add_sum_filter_not s
          (fun w => e i (w.foldr (fun j => f j) x₀) ∉ qMul (wordLattice f x₀)), ← ht] at h1
        have h2 : (∑ w ∈ t, algebraMap ℚ regularAtZero (c w) •
            e i (w.foldr (fun j => f j) x₀)) ∈ qMul L' := by
          refine (add_mem_cancel_right (sum_mem fun w hw => ?_)).1 h1
          exact Submodule.smul_mem _ _
            (qMul_mono hle (not_not.1 (Finset.mem_filter.1 hw).2))
        rw [Finset.sum_image hinju]
        refine (add_mem_cancel_right (?_ : (∑ w ∈ t, algebraMap ℚ regularAtZero (c w) •
          (e i (w.foldr (fun j => f j) x₀) - (u w).foldr (fun j => f j) x₀)) ∈ qMul L')).1 ?_
        · exact sum_mem fun w hw => Submodule.smul_mem _ _
            (qMul_mono hle (hu w (Finset.mem_filter.1 hw).2).2)
        · rw [← Finset.sum_add_distrib]
          convert h2 using 1
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [hc' w hw, ← smul_add, add_sub_cancel]
      have hz := ih (t.image u) (fun z hz => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
          have := (hu w (Finset.mem_filter.1 hw).2).1
          have := hlen w (Finset.mem_filter.1 hw).1
          omega)
        (fun z hz => by obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz; exact hnu w hw)
        (fun z hz z' hz' h => by
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
          obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hz'
          rw [hcl w hw w' hw' h]) c' himg
      have hvn : v.foldr (fun j => f j) x₀ ∉ qMul (wordLattice f x₀) := fun h =>
        hns _ hmem (map_mem_qMul _ (map_mem_wordLattice i) h)
      have hev : e i ((i :: v).foldr (fun j => f j) x₀) - v.foldr (fun j => f j) x₀ ∈
          qMul (wordLattice f x₀) :=
        (hfe i v (i :: v) hvn (hns _ hmem)).1 (by simp)
      have hmem_t : i :: v ∈ t := Finset.mem_filter.2 ⟨hmem, fun h => hvn (by
        simpa using sub_mem h hev)⟩
      rw [← hc' _ hmem_t]
      exact hz _ (Finset.mem_image_of_mem u hmem_t)
    intro w hw
    cases w with
    | cons i v => exact hcons i v hw
    | nil =>
      refine hscalar _ ?_
      rwa [Finset.sum_eq_single_of_mem ([] : List ι) hw fun v hv hne' => by
        cases v with
        | nil => exact absurd rfl hne'
        | cons i v => rw [hcons i v hv, map_zero, zero_smul]] at hc

/-- A crystal basis for any subspaces that contains the class of `x₀` is spanned by the word
vectors. -/
theorem eq_wordLattice_of_isCrystalBasis {W : κ → Submodule (RatFunc ℚ) M}
    {B' : Set (Reduction L')} (hL : IsLattice (wordLattice f x₀))
    (hB : IsReductionBasis (wordClasses f x₀))
    (he : IsShortening e f x₀) (hfe : IsPairing e f x₀) (h' : IsCrystalBasis W e f L' B')
    (hx₀ : ∃ h : x₀ ∈ L', reduce ⟨x₀, h⟩ ∈ B') :
    (⟨L', B'⟩ : Σ L : Submodule regularAtZero M, Set (Reduction L)) =
      ⟨wordLattice f x₀, wordClasses f x₀⟩ := by
  classical
  obtain ⟨hx, hxB⟩ := hx₀
  have hne : (RatFunc.X : RatFunc ℚ)⁻¹ • x₀ ∉ L' := fun h =>
    zero_notMem_of_isReductionBasis h'.basis
      (by rwa [(reduce_eq_zero_iff (v := (⟨x₀, hx⟩ : L'))).2 h] at hxB)
  have hle : wordLattice f x₀ ≤ L' :=
    Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact foldr_mem_of_map_mem h'.f_mem hx w)
  have hinter : ∀ z ∈ wordLattice f x₀, z ∈ qMul L' → z ∈ qMul (wordLattice f x₀) := by
    intro z hz hz'
    obtain ⟨c, ⟨hc, hsum⟩, -⟩ := hB (reduce ⟨z, hz⟩)
    have hw : ∀ b : c.support, ∃ w : List ι,
        reduce ⟨_, foldr_mem_wordLattice f x₀ w⟩ = (b : Reduction (wordLattice f x₀)) :=
      fun b => (hc b.2).2
    choose w hw using hw
    let a : List ι → ℚ := fun l => if h : ∃ b : c.support, w b = l then c h.choose else 0
    have hwinj : Function.Injective w := fun b b' h => Subtype.ext (by rw [← hw, ← hw]; simp [h])
    have ha : ∀ b, a (w b) = c b := fun b => by
      have h : ∃ b' : c.support, w b' = w b := ⟨b, rfl⟩
      simp only [a, dif_pos h]
      rw [hwinj h.choose_spec]
    have hdiff : z - ∑ l ∈ Finset.univ.image w,
        algebraMap ℚ regularAtZero (a l) • l.foldr (fun j => f j) x₀ ∈
          qMul (wordLattice f x₀) := by
      rw [Finset.sum_image fun b _ b' _ h => hwinj h]
      have h0 : reduce ((⟨z, hz⟩ : wordLattice f x₀) - ∑ b : c.support,
          algebraMap ℚ regularAtZero (a (w b)) •
            (⟨_, foldr_mem_wordLattice f x₀ (w b)⟩ : wordLattice f x₀)) = 0 := by
        rw [reduce, Submodule.Quotient.mk_sub, sub_eq_zero, ← Submodule.mkQ_apply,
          ← Submodule.mkQ_apply, map_sum, Submodule.mkQ_apply, ← reduce, ← hsum, Finsupp.sum,
          ← Finset.sum_coe_sort]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_smul, Submodule.mkQ_apply, ← reduce, hw, ha]
      simpa using (reduce_eq_zero_iff).1 h0
    have hzero := coeff_eq_zero he hfe hle h'.e_mem hne
      ((Finset.univ.image w).sup List.length) (Finset.univ.image w)
      (fun l hl => Finset.le_sup (f := List.length) hl)
      (fun l hl h => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hl
        exact (hc b.2).1 (by rw [← hw b]; exact (reduce_eq_zero_iff).2 h))
      (fun l hl l' hl' h => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hl
        obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 hl'
        refine congrArg w (Subtype.ext ?_)
        rw [← hw, ← hw, reduce, reduce, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, ← reduce,
          reduce_eq_zero_iff]
        exact h)
      a (by simpa using sub_mem hz' (qMul_mono hle hdiff))
    rwa [Finset.sum_eq_zero fun l hl => by rw [hzero l hl, map_zero, zero_smul], sub_zero]
      at hdiff
  have hLL : L' = wordLattice f x₀ := le_antisymm (fun y hy => by
    obtain ⟨k, hk⟩ := exists_pow_smul_mem hL y
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      refine ih ?_
      have h1 := hinter _ hk (by
        rw [mem_qMul, pow_succ', smul_smul, ← mul_assoc, inv_mul_cancel₀ RatFunc.X_ne_zero,
          one_mul]
        exact L'.smul_mem ⟨_, pow_mem X_mem_regularAtZero k⟩ hy)
      rwa [mem_qMul, pow_succ', smul_smul, ← mul_assoc, inv_mul_cancel₀ RatFunc.X_ne_zero,
        one_mul] at h1) hle
  subst hLL
  have hnil : ∀ w : List ι, reduce (⟨_, foldr_mem_wordLattice f x₀ w⟩ : wordLattice f x₀) = 0 ∨
      reduce (⟨_, foldr_mem_wordLattice f x₀ w⟩ : wordLattice f x₀) ∈ B' := by
    intro w
    induction w with
    | nil => exact Or.inr hxB
    | cons i w ih =>
      have e1 : reduce (⟨_, foldr_mem_wordLattice f x₀ (i :: w)⟩ : wordLattice f x₀) =
          reductionMap (f i) (h'.f_mem i) (reduce ⟨_, foldr_mem_wordLattice f x₀ w⟩) := rfl
      rcases ih with h | h
      · exact Or.inl (by rw [e1, h, map_zero])
      · rw [e1]
        exact Set.mem_insert_iff.1 (h'.f_reduction i _ h)
  have hsub : wordClasses f x₀ ⊆ B' := by
    rintro _ ⟨h0, w, rfl⟩
    exact (hnil w).resolve_left h0
  have : B' = wordClasses f x₀ := Set.Subset.antisymm (fun b hb => by
    obtain ⟨c, ⟨hc, hsum⟩, -⟩ := hB b
    obtain ⟨d, -, huniq⟩ := h'.basis b
    have h1 : c = d := huniq c ⟨hc.trans hsub, hsum⟩
    have h2 : Finsupp.single b 1 = d := huniq _ ⟨by
      simpa [Finsupp.support_single _ (one_ne_zero (α := ℚ))] using hb, by simp⟩
    refine hc ?_
    rw [h1, ← h2]
    simp) hsub
  rw [this]

end wordVectors

end Canon.CrystalLattice

namespace Canon.RootDatum

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] (R : RootDatum D X)

lemma natRootHom_injective (hR : LinearIndependent ℤ R.root) :
    Function.Injective R.natRootHom := fun ν ν' h => by
  have h' := hR.finsuppLinearCombination_injective (a₁ := ν.mapRange Nat.cast Nat.cast_zero)
    (a₂ := ν'.mapRange Nat.cast Nat.cast_zero) (by simpa [natRootHom, rootHom] using h)
  exact Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective h'

lemma highestWeightPart_apply (hR : LinearIndependent ℤ R.root)
    (lam : {x : X // R.IsDominant x}) (ν : I →₀ ℕ) :
    R.highestWeightPart lam ((lam : X) - R.natRootHom ν) =
      (NegativeHalf.weightSpace ν).map
        (QuantumGroup.projHighestWeight D (R.dominantValues lam)) := by
  refine le_antisymm (iSup₂_le fun ν' h => ?_) (le_iSup₂_of_le ν rfl le_rfl)
  rw [natRootHom_injective R hR (sub_right_inj.1 h)]

lemma iSupIndep_highestWeightPart (hR : LinearIndependent ℤ R.root)
    (lam : {x : X // R.IsDominant x})
    (h : iSupIndep fun ν : I →₀ ℕ => (NegativeHalf.weightSpace ν).map
      (QuantumGroup.projHighestWeight D (R.dominantValues lam))) :
    iSupIndep (R.highestWeightPart lam) := by
  intro μ
  by_cases hμ : ∃ ν, (lam : X) - R.natRootHom ν = μ
  · obtain ⟨ν, rfl⟩ := hμ
    rw [highestWeightPart_apply R hR]
    refine (h ν).mono_right (iSup₂_le fun μ' hne => iSup₂_le fun ν' h' => ?_)
    refine le_iSup₂_of_le ν' (fun he => hne ?_) le_rfl
    rw [← h', he]
  · have : R.highestWeightPart lam μ = ⊥ :=
      le_bot_iff.1 (iSup₂_le fun ν h' => absurd ⟨ν, h'⟩ hμ)
    rw [this]
    exact disjoint_bot_left

end Canon.RootDatum

end
