import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BoxEnds
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-!
# Room for boxes

Bounds at the vertices of an index, increasing along the vertices and inside the intervals of a
grid, leave room for interior boxes between them. Hence boxes given on a closed subspace of the
parameters lie in interior boxes given on the whole simplex, for every coarser index.
-/

open CategoryTheory Set OrderDual

namespace Canon.Bordism.BoxEnds

variable {n : ℕ} {k : MultiSimplex n} {a : SimplexCategory}
  {I : IntervalGrid (fun i ↦ (k i).len) a.len} {θ : Over k} {A : Over a}

/-- The lower end of the interval at a vertex of an index, over the simplex `A`. -/
noncomputable def lower (I : IntervalGrid (fun i ↦ (k i).len) a.len) (θ : Over k) (A : Over a)
    (i : Fin n) (v : Fin ((θ.left i).len + 1)) : C(TopologicalSimplex A.left.len, ℝ) :=
  ⟨fun s ↦ (I i).lo ((θ.hom i).toOrderHom v) (TopologicalSimplex.map A.hom s),
    ((I i).continuous_lo _).comp (TopologicalSimplex.map A.hom).continuous⟩

/-- The upper end of the interval at a vertex of an index, over the simplex `A`. -/
noncomputable def upper (I : IntervalGrid (fun i ↦ (k i).len) a.len) (θ : Over k) (A : Over a)
    (i : Fin n) (v : Fin ((θ.left i).len + 1)) : C(TopologicalSimplex A.left.len, ℝ) :=
  ⟨fun s ↦ (I i).hi ((θ.hom i).toOrderHom v) (TopologicalSimplex.map A.hom s),
    ((I i).continuous_hi _).comp (TopologicalSimplex.map A.hom).continuous⟩

/-- Bounds at the vertices leave room for interior boxes between them. -/
theorem exists_isBoxes_between {a₀ b₀ : ∀ i, Fin ((θ.left i).len + 1) →
      C(TopologicalSimplex A.left.len, ℝ)}
    (ha : ∀ i s, Monotone fun v ↦ a₀ i v s) (hb : ∀ i s, Monotone fun v ↦ b₀ i v s)
    (hla : ∀ i v s, lower I θ A i v s ≤ a₀ i v s) (hbu : ∀ i v s, b₀ i v s ≤ upper I θ A i v s)
    (hab : ∀ i v s, a₀ i v s < b₀ i v s) :
    ∃ z : BoxEnds θ A, z.IsBoxes I ∧
      ∀ i e s, z.left i e s ≤ b₀ i e.castSucc s ∧ a₀ i e.succ s ≤ z.right i e s := by
  let q : ℝ → ∀ i, Fin ((θ.left i).len + 1) → C(TopologicalSimplex A.left.len, ℝ) :=
    fun t i v ↦ (1 - t) • a₀ i v + t • b₀ i v
  have q_apply : ∀ t i v s, q t i v s = (1 - t) * a₀ i v s + t * b₀ i v s := fun _ _ _ _ ↦ rfl
  have q_mem : ∀ {t}, 0 < t → t < 1 → ∀ i v s, q t i v s ∈ Ioo (a₀ i v s) (b₀ i v s) :=
    fun {t} h₀ h₁ i v s ↦ by
      constructor <;> rw [q_apply] <;> nlinarith [hab i v s]
  have q_lt : ∀ {t t'}, 0 ≤ t → t ≤ 1 → t < t' → ∀ i v v', v ≤ v' → ∀ s,
      q t i v s < q t' i v' s := fun {t t'} h₀ h₁ h i v v' hv s ↦ by
    rw [q_apply, q_apply]
    nlinarith [hab i v' s, ha i s hv, hb i s hv]
  let w : Fin n → ℝ := fun i ↦ 2 * (θ.left i).len + 2
  have hw : ∀ i, 0 < w i := fun i ↦ by positivity
  have hbound : ∀ i (e : Fin (θ.left i).len), (2 * e.val + 2 : ℝ) < w i := fun i e ↦ by
    have : (e.val : ℝ) + 1 ≤ (θ.left i).len := by exact_mod_cast e.isLt
    simp only [w]
    linarith
  have t_pos : ∀ i (e : Fin (θ.left i).len), 0 < (2 * e.val + 1 : ℝ) / w i := fun i e ↦
    div_pos (by positivity) (hw i)
  have t_lt : ∀ i (e : Fin (θ.left i).len), (2 * e.val + 1 : ℝ) / w i < (2 * e.val + 2 : ℝ) / w i :=
    fun i e ↦ (div_lt_div_iff_of_pos_right (hw i)).2 (by linarith)
  have t_one : ∀ i (e : Fin (θ.left i).len), (2 * e.val + 2 : ℝ) / w i < 1 := fun i e ↦
    (div_lt_one (hw i)).2 (hbound i e)
  refine ⟨fun j ↦ (toDual (q ((2 * j.2.val + 1 : ℝ) / w j.1) j.1 j.2.castSucc),
    q ((2 * j.2.val + 2 : ℝ) / w j.1) j.1 j.2.succ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun i e s ↦ q_lt (t_pos i e).le ((t_lt i e).trans (t_one i e)).le (t_lt i e) i _ _
      (Fin.castSucc_le_succ e) s
  · intro i e s
    obtain ⟨h₁, h₂⟩ := q_mem (t_pos i e) ((t_lt i e).trans (t_one i e)) i e.castSucc s
    exact ⟨(hla i _ s).trans_lt h₁, h₂.trans_le (hbu i _ s)⟩
  · intro i e s
    obtain ⟨h₁, h₂⟩ := q_mem ((t_pos i e).trans (t_lt i e)) (t_one i e) i e.succ s
    exact ⟨(hla i _ s).trans_lt h₁, h₂.trans_le (hbu i _ s)⟩
  · intro i e e' he s
    refine q_lt ((t_pos i e).trans (t_lt i e)).le (t_one i e).le ?_ i _ _
      (Fin.le_def.2 (Nat.succ_le_of_lt he)) s
    have : (e.val : ℝ) + 1 ≤ e'.val := by exact_mod_cast Fin.lt_def.1 he
    exact (div_lt_div_iff_of_pos_right (hw i)).2 (by linarith)
  · exact fun i e s ↦ ⟨(q_mem (t_pos i e) ((t_lt i e).trans (t_one i e)) i e.castSucc s).2.le,
      (q_mem ((t_pos i e).trans (t_lt i e)) (t_one i e) i e.succ s).1.le⟩

/-- Every index has interior boxes over every simplex. -/
theorem exists_isBoxes (I : IntervalGrid (fun i ↦ (k i).len) a.len) (θ : Over k) (A : Over a) :
    ∃ z : BoxEnds θ A, z.IsBoxes I := by
  obtain ⟨z, hz, -⟩ := exists_isBoxes_between (I := I) (a₀ := lower I θ A) (b₀ := upper I θ A)
    (fun i s v v' h ↦ (I i).monotone_lo _ ((θ.hom i).toOrderHom.monotone h))
    (fun i s v v' h ↦ (I i).monotone_hi _ ((θ.hom i).toOrderHom.monotone h))
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun i _ _ ↦ (I i).lo_lt_hi _ _)
  exact ⟨z, hz⟩

variable {T : Type} [TopologicalSpace T] {j : MultiSimplex n}

/-- Interior boxes on a closed subspace of the parameters lie in interior boxes on the whole
simplex for every coarser index. -/
theorem exists_isBoxes_contains {f : C(T, TopologicalSimplex A.left.len)}
    (hf : Topology.IsClosedEmbedding f) (g : j ⟶ k) (ψ : θ.left ⟶ j) (hψ : ψ ≫ g = θ.hom)
    {L R : ∀ i, Fin (j i).len → C(T, ℝ)}
    (hL : ∀ i e s, L i e s ∈
      Ioo ((I i).lo ((g i).toOrderHom e.castSucc) (TopologicalSimplex.map A.hom (f s)))
        ((I i).hi ((g i).toOrderHom e.castSucc) (TopologicalSimplex.map A.hom (f s))))
    (hR : ∀ i e s, R i e s ∈
      Ioo ((I i).lo ((g i).toOrderHom e.succ) (TopologicalSimplex.map A.hom (f s)))
        ((I i).hi ((g i).toOrderHom e.succ) (TopologicalSimplex.map A.hom (f s))))
    (hord : ∀ i e e', e < e' → ∀ s, R i e s < L i e' s) :
    ∃ z : BoxEnds θ A, z.IsBoxes I ∧ z.Contains f ψ L R := by
  choose L' hL' using fun i e ↦ ContinuousMap.exists_extension hf (L i e)
  choose R' hR' using fun i e ↦ ContinuousMap.exists_extension hf (R i e)
  have hL'' : ∀ i e s, L' i e (f s) = L i e s := fun i e s ↦ DFunLike.congr_fun (hL' i e) s
  have hR'' : ∀ i e s, R' i e (f s) = R i e s := fun i e s ↦ DFunLike.congr_fun (hR' i e) s
  -- the bounds which keep clear of the given boxes
  let below := fun i v (o : Option (Fin (j i).len)) ↦ o.elim (lower I θ A i v)
    fun e ↦ if e.val < ((ψ i).toOrderHom v).val then R' i e else lower I θ A i v
  let above := fun i v (o : Option (Fin (j i).len)) ↦ o.elim (upper I θ A i v)
    fun e ↦ if ((ψ i).toOrderHom v).val ≤ e.val then L' i e else upper I θ A i v
  let a₁ := fun i v ↦ Finset.univ.sup' Finset.univ_nonempty (below i v)
  let b₁ := fun i v ↦ Finset.univ.inf' Finset.univ_nonempty (above i v)
  have mono_lower : ∀ i s, Monotone fun v ↦ lower I θ A i v s := fun i s v v' h ↦
    (I i).monotone_lo _ ((θ.hom i).toOrderHom.monotone h)
  have mono_upper : ∀ i s, Monotone fun v ↦ upper I θ A i v s := fun i s v v' h ↦
    (I i).monotone_hi _ ((θ.hom i).toOrderHom.monotone h)
  have le_a₁ : ∀ i v o s, below i v o s ≤ a₁ i v s := fun i v o s ↦
    Finset.le_sup' (below i v) (Finset.mem_univ o) s
  have b₁_le : ∀ i v o s, b₁ i v s ≤ above i v o s := fun i v o s ↦
    Finset.inf'_le (above i v) (Finset.mem_univ o) s
  have mono_a₁ : ∀ i s, Monotone fun v ↦ a₁ i v s := fun i s v v' h ↦ by
    show a₁ i v s ≤ a₁ i v' s
    simp only [a₁, ContinuousMap.sup'_apply]
    refine Finset.sup'_le _ _ fun o _ ↦ ?_
    rcases o with _ | e
    · exact (mono_lower i s h).trans (Finset.le_sup' (fun o ↦ below i v' o s)
        (Finset.mem_univ none))
    · refine le_trans ?_ (Finset.le_sup' (fun o ↦ below i v' o s) (Finset.mem_univ
        (if e.val < ((ψ i).toOrderHom v).val then some e else none)))
      by_cases he : e.val < ((ψ i).toOrderHom v).val
      · simp [below, he, he.trans_le (Fin.le_def.1 ((ψ i).toOrderHom.monotone h))]
      · simpa [below, he] using mono_lower i s h
  have mono_b₁ : ∀ i s, Monotone fun v ↦ b₁ i v s := fun i s v v' h ↦ by
    show b₁ i v s ≤ b₁ i v' s
    simp only [b₁, ContinuousMap.inf'_apply]
    refine Finset.le_inf' _ _ fun o _ ↦ ?_
    rcases o with _ | e
    · exact (Finset.inf'_le (fun o ↦ above i v o s) (Finset.mem_univ none)).trans
        (mono_upper i s h)
    · refine le_trans (Finset.inf'_le (fun o ↦ above i v o s) (Finset.mem_univ
        (if ((ψ i).toOrderHom v').val ≤ e.val then some e else none))) ?_
      by_cases he : ((ψ i).toOrderHom v').val ≤ e.val
      · simp [above, he, (Fin.le_def.1 ((ψ i).toOrderHom.monotone h)).trans he]
      · simpa [above, he] using mono_upper i s h
  -- on the subspace there is room between them
  have room : ∀ i v s, a₁ i v (f s) < b₁ i v (f s) := fun i v s ↦ by
    have hv : (θ.hom i).toOrderHom v = (g i).toOrderHom ((ψ i).toOrderHom v) := by
      rw [← hψ]; rfl
    have hlh : lower I θ A i v (f s) < upper I θ A i v (f s) := (I i).lo_lt_hi _ _
    simp only [a₁, b₁, ContinuousMap.sup'_apply, ContinuousMap.inf'_apply, Finset.sup'_lt_iff,
      Finset.lt_inf'_iff]
    intro o' _ o _
    have hlow : ∀ e : Fin (j i).len, ((ψ i).toOrderHom v).val ≤ e.val →
        lower I θ A i v (f s) < L i e s := fun e he ↦ by
      refine lt_of_le_of_lt ((I i).monotone_lo _ ?_) (hL i e s).1
      rw [hv]
      exact (g i).toOrderHom.monotone (Fin.le_def.2 (by simpa using he))
    have hupp : ∀ e : Fin (j i).len, e.val < ((ψ i).toOrderHom v).val →
        R i e s < upper I θ A i v (f s) := fun e he ↦ by
      refine lt_of_lt_of_le (hR i e s).2 ((I i).monotone_hi _ ?_)
      rw [hv]
      exact (g i).toOrderHom.monotone (Fin.le_def.2 (by simpa using he))
    rcases o with _ | e <;> rcases o' with _ | e' <;>
      simp only [below, above, Option.elim_none, Option.elim_some]
    · exact hlh
    · split_ifs with h'
      · exact hL'' i e' s ▸ hlow e' h'
      · exact hlh
    · split_ifs with h
      · exact hR'' i e s ▸ hupp e h
      · exact hlh
    · split_ifs with h h' h'
      · rw [hR'', hL'']
        exact hord i e e' (Fin.lt_def.2 (h.trans_le h')) s
      · exact hR'' i e s ▸ hupp e h
      · exact hL'' i e' s ▸ hlow e' h'
      · exact hlh
  -- move the bounds to those of the grid where there is none
  let bad : Set (TopologicalSimplex A.left.len) :=
    ⋃ i, ⋃ v, {s | b₁ i v s ≤ a₁ i v s}
  obtain ⟨u, hu₀, hu₁, hu⟩ := exists_continuous_zero_one_of_isClosed hf.isClosed_range
    (show IsClosed bad from isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun v ↦
      isClosed_le (b₁ i v).continuous (a₁ i v).continuous)
    (Set.disjoint_left.2 fun x ⟨s, hs⟩ hx ↦ by
      obtain ⟨i, v, h⟩ := by simpa [bad] using hx
      exact absurd (room i v s) (not_lt.2 (hs ▸ h)))
  obtain ⟨z, hz, hzb⟩ := exists_isBoxes_between (I := I)
    (a₀ := fun i v ↦ (1 - u) * a₁ i v + u * lower I θ A i v)
    (b₀ := fun i v ↦ (1 - u) * b₁ i v + u * upper I θ A i v)
    (fun i s v v' h ↦ add_le_add
      (mul_le_mul_of_nonneg_left (mono_a₁ i s h) (sub_nonneg.2 (hu s).2))
      (mul_le_mul_of_nonneg_left (mono_lower i s h) (hu s).1))
    (fun i s v v' h ↦ add_le_add
      (mul_le_mul_of_nonneg_left (mono_b₁ i s h) (sub_nonneg.2 (hu s).2))
      (mul_le_mul_of_nonneg_left (mono_upper i s h) (hu s).1))
    (fun i v s ↦ by
      show _ ≤ (1 - u s) * a₁ i v s + u s * lower I θ A i v s
      have : lower I θ A i v s ≤ a₁ i v s := le_a₁ i v none s
      nlinarith [(hu s).2, (hu s).1])
    (fun i v s ↦ by
      show (1 - u s) * b₁ i v s + u s * upper I θ A i v s ≤ _
      have : b₁ i v s ≤ upper I θ A i v s := b₁_le i v none s
      nlinarith [(hu s).2, (hu s).1])
    (fun i v s ↦ by
      show (1 - u s) * a₁ i v s + u s * lower I θ A i v s <
        (1 - u s) * b₁ i v s + u s * upper I θ A i v s
      have hlh : lower I θ A i v s < upper I θ A i v s := (I i).lo_lt_hi _ _
      by_cases hs : b₁ i v s ≤ a₁ i v s
      · have : u s = 1 := hu₁ (Set.mem_iUnion₂.2 ⟨i, v, hs⟩)
        simp [this, hlh]
      · rcases (hu s).2.lt_or_eq with h | h
        · nlinarith [not_le.1 hs, (hu s).1]
        · simp [h, hlh])
  refine ⟨z, hz, fun i e γ hγ s ↦ ?_⟩
  have hu' : u (f s) = 0 := hu₀ (Set.mem_range_self s)
  obtain ⟨h₁, h₂⟩ := hzb i γ (f s)
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
    ContinuousMap.one_apply, hu', sub_zero, one_mul, zero_mul, add_zero] at h₁ h₂
  constructor
  · have := h₁.trans (b₁_le i γ.castSucc (some e) (f s))
    simpa [above, show ((ψ i).toOrderHom γ.castSucc).val ≤ e.val from hγ.1, hL''] using this
  · have := (le_a₁ i γ.succ (some e) (f s)).trans h₂
    simpa [below, show e.val < ((ψ i).toOrderHom γ.succ).val from hγ.2, hR''] using this

end Canon.Bordism.BoxEnds
