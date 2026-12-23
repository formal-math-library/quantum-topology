/-
The table of two codes of pieces from the lists of members.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallMembers
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.UngluedEnds
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.CodeNumbers

/-!
# Tables of codes of pieces

At a mirrored cusp every invertible matrix is realised, and no other standard vertex has a
commutative group.  So lists of members for the pairs of vertices that are not cusps, with their
unglued ends filled, make the table of two codes.

## Main definitions

* `LowDimensionalTopology.PieceCode.HasCusps`.

## Main results

* `LowDimensionalTopology.PieceCode.exists_not_commute`, `LowDimensionalTopology.PieceCode.isTable`.
-/

open DihedralGroup LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems LowDimensionalTopology.Refuter
  LowDimensionalTopology.Fibred

noncomputable section

namespace LowDimensionalTopology.PieceCode

variable {c c' : PieceCode}
  {χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {χ' : listedGroup c'.1.toGraphCode.presentation →* Multiplicative (ZMod 2)}
  {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))}
  {m' : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c'.1.toGraphCode.vertex e.1))}

/-- The cusp vertices are mirrored cusps whose even elements form the end. -/
def HasCusps (c : PieceCode)
    (χ : listedGroup c.1.toGraphCode.presentation →* Multiplicative (ZMod 2))
    (m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.1.toGraphCode.vertex e.1))) : Prop :=
  ∀ v : Fin c.1.toGraphCode.numVertices, c.isCusp v = true → ∃ ι r, m (v, 0) = .inl ι ∧
    Function.Injective ι ∧ IsMirroredCusp ι.range r ∧
      ∀ x, (c.markedVertex χ m v).parity x = 1 ↔ x ∈ ι.range

/-- A small vertex has one end, with number zero. -/
theorem numEnds_of_isSmall (hc : c.isStandard = true) {v : Fin c.1.toGraphCode.numVertices}
    (hs : c.isSmall v = true) : c.1.numEnds v = 1 := by
  have h := (isStandard_iff.1 hc).2.2.1 v
    (by simpa [GraphCode.numVertices, MarkedCode.toGraphCode] using v.2)
  simp only [smallTest, hs, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h.1

/-- The ends of a small vertex. -/
theorem eq_endNumber_of_isSmall (hc : c.isStandard = true)
    {v : Fin c.1.toGraphCode.numVertices} (hs : c.isSmall v = true) {e : ℕ}
    (he : e ∈ (c.markedVertex χ m v).ends) : e = c.1.endNumber (v, 0) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
  rw [numEnds_of_isSmall hc hs, List.mem_range, Nat.lt_one_iff] at hi
  rw [hi]

/-- **Standard vertices other than cusps are not commutative.** -/
theorem exists_not_commute (hc : c.isStandard = true) (hm : c.1.HasMarks m)
    {v : Fin c.1.toGraphCode.numVertices}
    (hv : IsStandardVertex (c.gluedVertex χ m v) (c.isSmall v = true)) (hk : c.HasKindData m v)
    (hncusp : c.isCusp v = false) :
      ∃ a b : listedGroup (c.1.toGraphCode.vertex v), ¬ Commute a b := by
  by_cases hs : c.isSmall v = true
  swap
  · obtain ⟨⟨a, b, hab⟩, -⟩ := hv.rigid hs
    exact ⟨(a * a : (c.gluedVertex χ m v).parity.ker), (b * b : (c.gluedVertex χ m v).parity.ker),
      fun h => hab (Subtype.ext h)⟩
  have hone := numEnds_of_isSmall hc hs
  have hlt : ((v : ℕ), 0).2 < c.1.numEnds v := by simp [hone]
  obtain ⟨hmark, hinj⟩ := hm ((v : ℕ), 0) hlt
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hs
  cases b
  · -- an annular end
    have hright : (c.1.endWords ((v : ℕ), 0)).1 = true := by
      simpa [isCusp, hb] using hncusp
    rcases hm0 : m ((v : ℕ), 0) with p | p <;> rw [hm0] at hmark hinj
    · exact absurd hmark.1 (by simp [hright])
    · refine ⟨p (1, sr 0), p (1, sr 1), fun hcomm => ?_⟩
      have h : (sr 0 : DihedralGroup 0) * sr 1 = sr 1 * sr 0 := congrArg Prod.snd
        (hinj (((map_mul p _ _).trans hcomm.eq).trans (map_mul p _ _).symm) :
          ((1, sr 0) : AnnulusEnd) * (1, sr 1) = (1, sr 1) * (1, sr 0))
      simp only [sr_mul_sr, DihedralGroup.r.injEq, sub_zero, zero_sub] at h
      simp only [ZMod] at h
      omega
  · -- a Klein vertex
    obtain ⟨e, he, g, hg, -⟩ := hv.small_end hs
    have hmem : e ∈ (c.markedVertex χ m v).ends := by
      have : e ∈ (c.gluedVertex χ m v).ends := by simp [he]
      exact List.mem_of_mem_filter this
    have hg' : g ∉ (m ((v : ℕ), 0)).range := by
      rw [← mark_endNumber (χ := χ) (m := m) v 0, ← eq_endNumber_of_isSmall hc hs hmem]
      exact hg
    refine ⟨g, coordVal (m ((v : ℕ), 0)) (1, 0), fun hcomm => ?_⟩
    have h := hk.2 hb g hg' 1 0
    rw [hcomm.eq, mul_inv_cancel_right] at h
    simpa using congrArg Prod.fst (coordVal_injective hinj h)

variable {K K' : Type} [Group K] [Group K'] {D D' : Type}
  {Γ : GraphGroup K (Fin c.1.toGraphCode.numVertices) D}
  {Γ' : GraphGroup K' (Fin c'.1.toGraphCode.numVertices) D'}
  (M : c.1.toGraphCode.Marking Γ) (hV : ∀ v, M.vertexEquiv v = v)
  (M' : c'.1.toGraphCode.Marking Γ') (hV' : ∀ v, M'.vertexEquiv v = v)
  (hwf : c.1.isWellFormed = true) (hm : c.1.HasMarks m)
  (hwf' : c'.1.isWellFormed = true) (hm' : c'.1.HasMarks m')

/-- **The table of two codes.** -/
theorem isTable (hc : c.isStandard = true) (hc' : c'.isStandard = true)
    (hv : ∀ v, IsStandardVertex (c.gluedVertex χ m v) (c.isSmall v = true))
    (hv' : ∀ v, IsStandardVertex (c'.gluedVertex χ' m' v) (c'.isSmall v = true))
    (hk : ∀ v, c.HasKindData m v) (hk' : ∀ v, c'.HasKindData m' v)
    (hcusp : c.HasCusps χ m) (hcusp' : c'.HasCusps χ' m') {table : MemberTable}
    {lies : ∀ (v : Fin c.1.toGraphCode.numVertices) (w : Fin c'.1.toGraphCode.numVertices),
      ℕ → listedGroup (c.1.toGraphCode.vertex v) ≃* listedGroup (c'.1.toGraphCode.vertex w) → Prop}
    (hmem : ∀ (v : Fin c.1.toGraphCode.numVertices) (w : Fin c'.1.toGraphCode.numVertices),
      c.isCusp v = false → c'.isCusp w = false →
      IsMemberList (c.markedVertex χ m v) (c'.markedVertex χ' m' w)
        ((table.getD v []).getD w []) (lies v w))
    (hfill : ∀ (v : Fin c.1.toGraphCode.numVertices) (w : Fin c'.1.toGraphCode.numVertices),
      c.isCusp v = false → c'.isCusp w = false →
      FillsEnds (c.markedVertex χ m v) (c'.markedVertex χ' m' w) c.1.gluedEnds) :
    MarkedGraph.IsTable (markedGraph M hV hwf hm χ) (markedGraph M' hV' hwf' hm' χ')
      (endsCode c) (endsCode c') table lies := by
  have hN : ∀ {c : PieceCode} (v : Fin c.1.toGraphCode.numVertices),
      ((v : ℕ) ∈ (endsCode c).2.1 ↔ c.isCusp v = true) := fun {c} v => by
    rw [mem_absorbing_iff, and_iff_right]
    simpa [GraphCode.numVertices, MarkedCode.toGraphCode] using v.2
  have hN' : ∀ {c : PieceCode} {v : Fin c.1.toGraphCode.numVertices},
      (v : ℕ) ∉ (endsCode c).2.1 → c.isCusp v = false := fun {c v} h => by
    rwa [hN, Bool.not_eq_true] at h
  have hiff : ∀ (v : Fin c.1.toGraphCode.numVertices) (w : Fin c'.1.toGraphCode.numVertices)
      (ψ : listedGroup (c.1.toGraphCode.vertex v) ≃*
      listedGroup (c'.1.toGraphCode.vertex w)),
      (v : ℕ) ∈ (endsCode c).2.1 ↔ (w : ℕ) ∈ (endsCode c').2.1 := by
    intro v w ψ
    rw [hN, hN]
    constructor
    · intro hcv
      by_contra hcw
      obtain ⟨a, b, hab⟩ := exists_not_commute hc' hm' (hv' w) (hk' w) (by simpa using hcw)
      obtain ⟨ι, r, -, -, hι, -⟩ := hcusp v hcv
      exact hab (by simpa using (hι.commute_all (ψ.symm a) (ψ.symm b)).map ψ)
    · intro hcw
      by_contra hcv
      obtain ⟨a, b, hab⟩ := exists_not_commute hc hm (hv v) (hk v) (by simpa using hcv)
      obtain ⟨ι, r, -, -, hι, -⟩ := hcusp' w hcw
      exact hab (by simpa using (hι.commute_all (ψ a) (ψ b)).map ψ.symm)
  refine ⟨fun v w hv hw => hmem v w (hN' hv) (hN' hw), fun v w hv₁ hw₁ d d' hd hd' T hT => ?_,
    fun v w ψ _ => hiff v w ψ, fun v w ψ hv₁ hψ σ N hact => ?_⟩
  · obtain ⟨ι, r, hι, hιinj, hcu, hpar⟩ := hcusp v ((hN v).1 hv₁)
    obtain ⟨ι', r', hι', hιinj', hcu', hpar'⟩ := hcusp' w ((hN w).1 hw₁)
    obtain ⟨φ, -, hφ⟩ := hcu.exists_equiv_torusMap hιinj hcu' hιinj' hT
    have hto : ∀ z ∈ ι.range, φ z ∈ ι'.range := by
      rintro _ ⟨y, rfl⟩
      exact ⟨_, (DFunLike.congr_fun hφ y).symm⟩
    refine ⟨φ, fun z => ?_, ?_⟩
    · have hz : ∀ a b : Multiplicative (ZMod 2), (a = 1 ↔ b = 1) → a = b := by decide
      refine hz _ _ ?_
      show (c'.markedVertex χ' m' w).parity (φ z) = 1 ↔ (c.markedVertex χ m v).parity z = 1
      rw [hpar, hpar']
      exact (mem_iff_of_index_two hcu.index_eq hcu'.not_mem φ hto z).symm
    · subst hd hd'
      have he := eq_endNumber_of_isSmall hc (isSmall_of_isCusp ((hN _).1 hv₁))
        ((markedGraph M hV hwf hm χ).num_mem d)
      have he' := eq_endNumber_of_isSmall hc' (isSmall_of_isCusp ((hN _).1 hw₁))
        ((markedGraph M' hV' hwf' hm' χ').num_mem d')
      show MarkedEnd.ActsBy _ ((c.markedVertex χ m _).mark _) ((c'.markedVertex χ' m' _).mark _) T
      rw [he, he', mark_endNumber, mark_endNumber, hι, hι']
      exact ⟨hT, 1, fun y => by
        rw [one_mul, inv_one, mul_one]; exact DFunLike.congr_fun hφ y⟩
  · have hw₁ : (w : ℕ) ∉ (endsCode c').2.1 := (hiff v w ψ).not.1 hv₁
    have hnum := hasNumbers M hV hwf hm hc hv
    obtain ⟨σ', N', hsame, hall⟩ := (hfill v w (hN' hv₁) (hN' hw₁)).exists_actsOnEnds hψ
      (σ := σ) (M := N) fun e he hg => by
        obtain ⟨g, hgl, rfl⟩ := List.mem_map.1 hg
        obtain ⟨d, hd⟩ := hnum.exists_dart hgl
        rw [← hd] at he ⊢
        exact hact d (hnum.disjoint _ _ _ ((markedGraph M hV hwf hm χ).num_mem d) he)
    exact ⟨σ', N', hall, fun d _ => hsame _
      (List.mem_map.2 ⟨_, hnum.glueOf_mem d, rfl⟩)⟩

end LowDimensionalTopology.PieceCode
