import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# A basis of joint eigenvectors from a triangular spanning family

Commuting operators `T i` act on a spanning family `v`, indexed by multidegrees `n`, by the scalars
`μ (n x i)` up to members of smaller degree. If the scalars separate a finite set `S` of
multidegrees, the members outside `S` reduce to smaller ones, each degree of `S` adds at most one
dimension and the dimension is at least the number of elements of `S`, then the space has a basis
of joint eigenvectors indexed by `S`.

## Main results

* `Canon.exists_basis_jointEigenvector_of_triangular`
-/

open Module

namespace Canon

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The vectors on which every `T i` is the scalar `a i`. -/
private def jointSpace (T : ι → End K V) (a : ι → K) : Submodule K V :=
  ⨅ i, (T i).eigenspace (a i)

private lemma mem_jointSpace {T : ι → End K V} {a : ι → K} {z : V} :
    z ∈ jointSpace T a ↔ ∀ i, T i z = a i • z := by
  simp [jointSpace]

/-- An operator commuting with the `T i` kills some joint eigenspaces and is a nonzero scalar,
modulo an invariant subspace, on the vectors with given eigenvalues modulo it. -/
private lemma exists_separator {T : ι → End K V} (hT : ∀ i j, Commute (T i) (T j)) (a : ι → K)
    {κ : Type*} (b : κ → ι → K) (F : Finset κ) (hF : ∀ t ∈ F, ∃ i, b t i ≠ a i) :
    ∃ (Q : End K V) (c : K), c ≠ 0 ∧ (∀ i, Commute (T i) Q) ∧
      (∀ t ∈ F, ∀ z ∈ jointSpace T (b t), Q z = 0) ∧
      ∀ M : Submodule K V, (∀ i, ∀ z ∈ M, T i z ∈ M) → ∀ z, (∀ i, T i z - a i • z ∈ M) →
        Q z - c • z ∈ M := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨1, 1, one_ne_zero, fun i => Commute.one_right _, by simp,
      fun M _ z _ => by simp⟩
  | insert t F _ ih =>
    obtain ⟨Q, c, hc, hQ, hkill, hmod⟩ := ih fun s hs => hF s (Finset.mem_insert_of_mem hs)
    obtain ⟨i, hi⟩ := hF t (Finset.mem_insert_self t F)
    refine ⟨(T i - b t i • 1) * Q, (a i - b t i) * c, mul_ne_zero (sub_ne_zero.2 hi.symm) hc,
      fun j => (((hT j i).sub_right ((Commute.one_right _).smul_right _))).mul_right (hQ j),
      fun s hs z hz => ?_, fun M hM z hz => ?_⟩
    · rcases Finset.mem_insert.1 hs with rfl | hs
      · have h : T i (Q z) = b s i • Q z := by
          rw [← Module.End.mul_apply, (hQ i).eq, Module.End.mul_apply, mem_jointSpace.1 hz i,
            map_smul]
        simp [h]
      · simp [hkill s hs z hz]
    · have h := M.add_mem
        (M.sub_mem (hM i _ (hmod M hM z hz)) (M.smul_mem (b t i) (hmod M hM z hz)))
        (M.smul_mem c (hz i))
      convert h using 1
      simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, map_sub, map_smul]
      module

variable [Finite ι] {X : Type*} {T : ι → End K V} {μ : ℕ → K} {S : Finset (ι → ℕ)} {v : X → V}
  {n : X → ι → ℕ}

/-- The part of the space of degrees of `S` below a given one. -/
private def lowerPart (T : ι → End K V) (μ : ℕ → K) (S : Finset (ι → ℕ)) (m : ι → ℕ) :
    Submodule K V :=
  ⨆ s : {s : ι → ℕ // s ∈ S ∧ s < m}, jointSpace T fun i => μ (s.1 i)

omit [Finite ι] in
private lemma span_step_le (x : X) (i : ι) :
    Submodule.span K (v '' {y | n y i < n x i ∧ ∀ j ≠ i, n y j = n x j}) ≤
      Submodule.span K (v '' {y | n y < n x}) :=
  Submodule.span_mono (Set.image_mono fun y hy => lt_of_le_of_ne (fun j => by
    rcases eq_or_ne j i with rfl | h
    exacts [hy.1.le, (hy.2 j h).le]) fun e => hy.1.ne (congrFun e i))

omit [Finite ι] in
/-- A member of a degree of `S` whose lower span lies in the lower part is a joint eigenvector of
its degree up to lower members. -/
private lemma exists_jointSpace_sub_mem (hcomm : ∀ i j, Commute (T i) (T j))
    (hμ : ∀ s ∈ S, ∀ t ∈ S, ∀ i, μ (s i) = μ (t i) → s i = t i)
    (hT : ∀ x i, T i (v x) - μ (n x i) • v x ∈
      Submodule.span K (v '' {y | n y i < n x i ∧ ∀ j ≠ i, n y j = n x j}))
    {x : X} (hS : n x ∈ S)
    (hlow : Submodule.span K (v '' {y | n y < n x}) ≤ lowerPart T μ S (n x)) :
    ∃ w ∈ jointSpace T (fun i => μ (n x i)),
      v x - w ∈ Submodule.span K (v '' {y | n y < n x}) := by
  classical
  obtain ⟨Q, c, hc, hQ, hkill, hmod⟩ := exists_separator hcomm (fun i => μ (n x i))
    (fun (s : ι → ℕ) i => μ (s i)) (S.filter (· < n x)) fun s hs => by
      rw [Finset.mem_filter] at hs
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hs.2.ne
      exact ⟨i, fun e => hi (hμ s hs.1 _ hS i e)⟩
  set L := Submodule.span K (v '' {y | n y < n x})
  have hinv : ∀ i, ∀ z ∈ L, T i z ∈ L := fun i z hz => by
    refine (Submodule.span_le.2 ?_ : L ≤ L.comap (T i)) hz
    rintro _ ⟨y, hy, rfl⟩
    have h1 : v y ∈ L := Submodule.subset_span ⟨y, hy, rfl⟩
    have h2 : T i (v y) - μ (n y i) • v y ∈ L :=
      Submodule.span_mono (Set.image_mono fun z (hz : n z < n y) => hz.trans hy)
        (span_step_le y i (hT y i))
    simpa using L.add_mem h2 (L.smul_mem (μ (n y i)) h1)
  have hker : L ≤ LinearMap.ker Q :=
    hlow.trans (iSup_le fun s z hz => hkill s.1 (Finset.mem_filter.2 s.2) z hz)
  have hy : ∀ i, T i (v x) - μ (n x i) • v x ∈ L := fun i => span_step_le x i (hT x i)
  refine ⟨c⁻¹ • Q (v x), mem_jointSpace.2 fun i => ?_, ?_⟩
  · have h := LinearMap.mem_ker.1 (hker (hy i))
    rw [map_sub, map_smul, sub_eq_zero] at h
    rw [map_smul, ← Module.End.mul_apply, (hQ i).eq, Module.End.mul_apply, h, smul_comm]
  · have h := L.smul_mem (-c⁻¹) (hmod L hinv _ hy)
    rwa [smul_sub, neg_smul, neg_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      neg_sub_neg] at h

/-- The lower span of each degree lies in the lower part. -/
private lemma span_lt_le_lowerPart (hcomm : ∀ i j, Commute (T i) (T j))
    (hμ : ∀ s ∈ S, ∀ t ∈ S, ∀ i, μ (s i) = μ (t i) → s i = t i)
    (hT : ∀ x i, T i (v x) - μ (n x i) • v x ∈
      Submodule.span K (v '' {y | n y i < n x i ∧ ∀ j ≠ i, n y j = n x j}))
    (hout : ∀ x, n x ∉ S → v x ∈ Submodule.span K (v '' {y | n y < n x})) (m : ι → ℕ) :
    Submodule.span K (v '' {y | n y < m}) ≤ lowerPart T μ S m := by
  induction m using WellFoundedLT.induction with
  | _ m ih =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    have hmono : Submodule.span K (v '' {z | n z < n y}) ≤ lowerPart T μ S m :=
      (ih (n y) hy).trans (iSup_le fun s =>
        le_iSup_of_le ⟨s.1, s.2.1, s.2.2.trans hy⟩ le_rfl)
    by_cases hS : n y ∈ S
    · obtain ⟨w, hw, h⟩ := exists_jointSpace_sub_mem hcomm hμ hT hS (ih (n y) hy)
      rw [← sub_add_cancel (v y) w]
      exact Submodule.add_mem _ (hmono h) (Submodule.mem_iSup_of_mem ⟨n y, hS, hy⟩ hw)
    · exact hmono (hout y hS)

/-- Commuting operators that are triangular on a spanning family, with separating scalars and at
most one dimension in each degree, have a basis of joint eigenvectors indexed by the degrees, if
the dimension is large enough. -/
theorem exists_basis_jointEigenvector_of_triangular [FiniteDimensional K V]
    (hcomm : ∀ i j, Commute (T i) (T j))
    (hμ : ∀ s ∈ S, ∀ t ∈ S, ∀ i, μ (s i) = μ (t i) → s i = t i)
    (hspan : Submodule.span K (Set.range v) = ⊤)
    (hT : ∀ x i, T i (v x) - μ (n x i) • v x ∈
      Submodule.span K (v '' {y | n y i < n x i ∧ ∀ j ≠ i, n y j = n x j}))
    (hout : ∀ x, n x ∉ S → v x ∈ Submodule.span K (v '' {y | n y < n x}))
    (hone : ∀ m ∈ S, ∃ w, ∀ x, n x = m →
      v x ∈ (K ∙ w) ⊔ Submodule.span K (v '' {y | n y < m}))
    (hlow : S.card ≤ finrank K V) {x₀ : X} (hx₀ : n x₀ = 0) (h₀ : (0 : ι → ℕ) ∈ S)
    (hv₀ : v x₀ ≠ 0) :
    ∃ b : Basis S K V, b ⟨0, h₀⟩ = v x₀ ∧
      ∀ i (m : S), T i (b m) = μ ((m : ι → ℕ) i) • b m := by
  classical
  have hlt := span_lt_le_lowerPart hcomm hμ hT hout
  -- the joint eigenspaces span
  have htop : ⊤ ≤ ⨆ m : S, jointSpace T fun i => μ ((m : ι → ℕ) i) := by
    refine hspan.ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨x, rfl⟩
    have hle : Submodule.span K (v '' {y | n y < n x}) ≤
        ⨆ m : S, jointSpace T fun i => μ ((m : ι → ℕ) i) :=
      (hlt (n x)).trans (iSup_le fun s => le_iSup_of_le ⟨s.1, s.2.1⟩ le_rfl)
    by_cases hS : n x ∈ S
    · obtain ⟨w, hw, h⟩ := exists_jointSpace_sub_mem hcomm hμ hT hS (hlt (n x))
      rw [← sub_add_cancel (v x) w]
      exact Submodule.add_mem _ (hle h) (Submodule.mem_iSup_of_mem ⟨n x, hS⟩ hw)
    · exact hle (hout x hS)
  -- each of them is at most a line
  have hline : ∀ m : S, ∃ u, (jointSpace T fun i => μ ((m : ι → ℕ) i)) ≤ K ∙ u := by
    rintro ⟨m, hm⟩
    obtain ⟨w, hw⟩ := hone m hm
    obtain ⟨Q, c, hc, -, hkill, hmod⟩ := exists_separator hcomm (fun i => μ (m i))
      (fun (s : ι → ℕ) i => μ (s i)) (S.erase m) fun s hs => by
        rw [Finset.mem_erase] at hs
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hs.1
        exact ⟨i, fun e => hi (hμ s hs.2 _ hm i e)⟩
    have key : ∀ x, Q (v x) ∈ K ∙ Q w := fun x => by
      induction h : n x using WellFoundedLT.induction generalizing x with
      | _ k ih =>
        subst h
        have hbelow : Submodule.span K (v '' {y | n y < n x}) ≤ (K ∙ Q w).comap Q :=
          Submodule.span_le.2 fun z ⟨y, hy, e⟩ => e ▸ ih (n y) hy y rfl
        by_cases hxm : n x = m
        · subst hxm
          obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hw x rfl)
          obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
          rw [← e, map_add, map_smul]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
            (hbelow hz)
        by_cases hS : n x ∈ S
        · obtain ⟨y, hy, h⟩ := exists_jointSpace_sub_mem hcomm hμ hT hS (hlt (n x))
          have h1 := hbelow h
          rw [Submodule.mem_comap, map_sub, hkill _ (Finset.mem_erase.2 ⟨hxm, hS⟩) _ hy,
            sub_zero] at h1
          exact h1
        · exact hbelow (hout x hS)
    refine ⟨Q w, fun z hz => ?_⟩
    have hz' : Q z = c • z := sub_eq_zero.1 ((Submodule.mem_bot K).1 (hmod ⊥
      (fun i y hy => by simp [(Submodule.mem_bot K).1 hy]) z
      fun i => by simp [mem_jointSpace.1 hz i]))
    rw [← inv_smul_smul₀ hc z, ← hz']
    exact Submodule.smul_mem _ _ ((Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact key x) :
      Submodule.span K (Set.range v) ≤ (K ∙ Q w).comap Q) (hspan ▸ Submodule.mem_top))
  choose u hu using hline
  let e : S → V := fun m => if (m : ι → ℕ) = 0 then v x₀ else
    if u m ∈ jointSpace T (fun i => μ ((m : ι → ℕ) i)) then u m else 0
  have hv₀' : v x₀ ∈ jointSpace T fun i => μ ((0 : ι → ℕ) i) := mem_jointSpace.2 fun i => by
    have h := hT x₀ i
    rw [show {y | n y i < n x₀ i ∧ ∀ j ≠ i, n y j = n x₀ j} = ∅ from
      Set.eq_empty_iff_forall_notMem.2 fun y hy => Nat.not_lt_zero (n y i)
        (by simpa [hx₀] using hy.1), Set.image_empty, Submodule.span_empty,
      Submodule.mem_bot, sub_eq_zero, hx₀] at h
    exact h
  have he : ∀ m : S, e m ∈ jointSpace T (fun i => μ ((m : ι → ℕ) i)) := fun m => by
    simp only [e]
    split_ifs with h h'
    exacts [h ▸ hv₀', h', Submodule.zero_mem _]
  have hle : ∀ m : S, (jointSpace T fun i => μ ((m : ι → ℕ) i)) ≤ K ∙ e m := fun m z hz => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hu m hz)
    simp only [e]
    split_ifs with h h'
    · obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hu m (h ▸ hv₀'))
      have hd0 : d ≠ 0 := fun e => hv₀ (by rw [← hd, e, zero_smul])
      rw [← hd, Submodule.mem_span_singleton]
      exact ⟨a * d⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hd0, mul_one]⟩
    · exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exact absurd (by simpa [smul_smul, ha] using Submodule.smul_mem _ a⁻¹ hz) h'
  have hsp : ⊤ ≤ Submodule.span K (Set.range e) := htop.trans (iSup_le fun m => (hle m).trans
    (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨m, rfl⟩)))
  have hcard : Fintype.card S = finrank K V := le_antisymm (by simpa using hlow)
    (by rw [← finrank_top K V, ← top_le_iff.1 hsp]; exact finrank_range_le_card e)
  refine ⟨basisOfTopLeSpanOfCardEqFinrank e hsp hcard, ?_, fun i m => ?_⟩
  · rw [coe_basisOfTopLeSpanOfCardEqFinrank]
    exact if_pos rfl
  · rw [coe_basisOfTopLeSpanOfCardEqFinrank]
    exact mem_jointSpace.1 (he m) i

end Canon
