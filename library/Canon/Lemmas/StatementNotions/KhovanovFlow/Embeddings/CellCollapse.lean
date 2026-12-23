/-
The collapse of an embedding of a cell in another cell.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.StatementNotions.KhovanovFlow.Embeddings.Collapse
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Cells

/-!
# The collapse of an embedding of a cell in another cell

Let two cells have interiors that are convex open sets of vector spaces, and let one cell be
embedded in the other one, its interior in the interior.  If the embedding is differentiable at one
point with an injective derivative and the dimensions agree, then its collapse is a homotopy
equivalence of the quotients of the cells by their boundaries.

## Main results

* `StatementNotions.KhovanovFlow.IsCellQuotient.exists_basedHomotopyEquiv_collapse`: the homotopy
  equivalence.
-/

open Set Topology ContinuousMap Module

namespace StatementNotions.KhovanovFlow.IsCellQuotient

variable {K P : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace P] {B : Set K}
  {p : P} {c : K → P}

/-- The quotient of a compact cell is compact. -/
theorem compactSpace (hc : IsCellQuotient B p c) : CompactSpace P := by
  refine ⟨?_⟩
  convert (isCompact_singleton (x := p)).union (isCompact_range hc.continuous)
  refine (eq_univ_of_forall fun y => ?_).symm
  by_cases hy : y = p
  · exact Or.inl hy
  · exact Or.inr (hc.exists_eq y hy)

variable {U : Type*} {k : U → K}

omit [TopologicalSpace K] [CompactSpace K] in
/-- The points of the interior do not lie in the boundary. -/
theorem notMem_of_range_eq (hkB : range k = Bᶜ) (x : U) : k x ∉ B :=
  (hkB ▸ mem_range_self x : k x ∈ Bᶜ)

omit [CompactSpace K] in
/-- The interior of the cell is sent to the complement of the base point. -/
theorem range_comp (hc : IsCellQuotient B p c) (hkB : range k = Bᶜ) : range (c ∘ k) = {p}ᶜ := by
  rw [Set.range_comp, hkB]
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩ h
    exact ha ((hc.eq_iff a).1 h)
  · intro hy
    obtain ⟨a, rfl⟩ := hc.exists_eq y hy
    exact ⟨a, fun ha => hy ((hc.eq_iff a).2 ha), rfl⟩

/-- The quotient is an open embedding on the interior of the cell. -/
theorem isOpenEmbedding_comp [T2Space P] [TopologicalSpace U] (hc : IsCellQuotient B p c)
    (hk : IsOpenEmbedding k) (hkB : range k = Bᶜ) : IsOpenEmbedding (c ∘ k) := by
  have hB := notMem_of_range_eq hkB
  refine .of_continuous_injective_isOpenMap (hc.continuous.comp hk.continuous)
    (fun x y h => hk.injective (hc.eq_of_eq _ (hB x) _ h)) fun O hO => ?_
  rw [← isClosed_compl_iff]
  convert (isClosed_singleton (x := p)).union
    ((hk.isOpenMap O hO).isClosed_compl.isCompact.image hc.continuous).isClosed
  ext y
  constructor
  · intro hy
    by_cases hyp : y = p
    · exact Or.inl hyp
    · obtain ⟨a, rfl⟩ := hc.exists_eq y hyp
      refine Or.inr ⟨a, ?_, rfl⟩
      rintro ⟨x, hx, rfl⟩
      exact hy ⟨x, hx, rfl⟩
  · rintro (rfl | ⟨a, ha, rfl⟩) ⟨x, hx, h⟩
    · exact hB x ((hc.eq_iff _).1 h)
    · exact ha ⟨x, hx, hc.eq_of_eq _ (hB x) a h⟩

variable {K' P' : Type*} [TopologicalSpace K'] [CompactSpace K'] [TopologicalSpace P'] [T2Space P]
  [T2Space P'] {B' : Set K'} {p' : P'} {c' : K' → P'}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The collapse of an embedding of cells is a homotopy equivalence.**  Let the interiors of two
cells be convex open sets `M` and `U` of vector spaces `V` and `W` of the same dimension.  Let `E`
be an injective map of the second cell to the first one that is given on the interior by a map `e`
of `U` to `M` with an injective derivative at one point.  Then there is a homotopy equivalence of
the quotients of the cells by their boundaries that is the inverse of `E` on the image of `E` and
sends all other points to the base point. -/
theorem exists_basedHomotopyEquiv_collapse (hc : IsCellQuotient B p c)
    (hc' : IsCellQuotient B' p' c') {M : Set V} (hM : IsOpen M) (hMc : Convex ℝ M) {k : M → K}
    (hk : IsOpenEmbedding k) (hkB : range k = Bᶜ) {U : Set W} (hU : IsOpen U) (hUc : Convex ℝ U)
    {k' : U → K'} (hk' : IsOpenEmbedding k') (hkB' : range k' = B'ᶜ) {E : K' → K}
    (hE : Continuous E) (hinj : Function.Injective E) {e : W → V} (hmaps : MapsTo e U M)
    (he : ∀ y : U, k ⟨e y, hmaps y.2⟩ = E (k' y)) {x : W} (hx : x ∈ U) {L : W →L[ℝ] V}
    (hL : HasFDerivAt e L x) (hLi : Function.Injective L) (hdim : finrank ℝ W = finrank ℝ V) :
    ∃ f : BasedHomotopyEquiv p p', (∀ a, f.toFun.1 (c (E a)) = c' a) ∧
      ∀ a, a ∉ range E → f.toFun.1 (c a) = p' := by
  have := hc.compactSpace
  have := hc'.compactSpace
  have hcont : ContinuousOn e U := by
    have h : Continuous fun y : U => (⟨e y, hmaps y.2⟩ : M) := by
      refine hk.isEmbedding.continuous_iff.2 ?_
      have : k ∘ (fun y : U => (⟨e y, hmaps y.2⟩ : M)) = E ∘ k' := funext he
      rw [this]
      exact hE.comp hk'.continuous
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h)
  have hinj' : InjOn e U := by
    intro y hy z hz h
    have h1 : E (k' ⟨y, hy⟩) = E (k' ⟨z, hz⟩) := by
      rw [← he, ← he]
      exact congrArg k (Subtype.ext h)
    exact congrArg Subtype.val (hk'.injective (hinj h1))
  have hopen : ∀ O ⊆ U, IsOpen O → IsOpen (e '' O) := fun O hOU hO =>
    Brouwer.isOpen_image_of_injOn_of_finrank_eq hdim hO (hcont.mono hOU) (hinj'.mono hOU)
  have hi := hc.isOpenEmbedding_comp hk hkB
  have hj := hc'.isOpenEmbedding_comp hk' hkB'
  have hi' := hc.range_comp hkB
  have hj' := hc'.range_comp hkB'
  have hemb : IsOpenEmbedding fun y : U => (c ∘ k) ⟨e y, hmaps y.2⟩ := by
    refine .of_continuous_injective_isOpenMap
      (hi.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 hcont).subtype_mk _))
      (fun y z h => Subtype.ext (hinj' y.2 z.2 (congrArg Subtype.val (hi.injective h))))
      fun O hO => ?_
    have h1 := hopen _ (Subtype.coe_image_subset U O) (hU.isOpenMap_subtype_val O hO)
    have h2 := hi.isOpenMap _ (h1.preimage continuous_subtype_val)
    convert h2 using 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨v, ⟨_, ⟨y, hy, rfl⟩, hyv⟩, rfl⟩
      exact ⟨y, hy, congrArg (c ∘ k) (Subtype.ext hyv)⟩
  obtain ⟨a, ha, ha'⟩ := exists_collapse hj hj' hemb
  obtain ⟨f, hf⟩ := KhovanovFlow.exists_basedHomotopyEquiv_collapse hM hMc hi hi' hU hUc hj hj'
    hcont hinj' hopen hmaps hx
    (L := (LinearMap.linearEquivOfInjective (L : W →ₗ[ℝ] V) hLi hdim).toContinuousLinearEquiv)
    hL a ha ha'
  have hB := notMem_of_range_eq hkB'
  have hkey : ∀ b, (∀ y : U, c b ≠ c (k ⟨e y, hmaps y.2⟩)) → f.toFun.1 (c b) = p' := fun b hb => by
    rw [hf]
    exact ha' _ fun y hy => hb y hy.symm
  have hkB1 := notMem_of_range_eq hkB
  refine ⟨f, fun b => ?_, fun b hb => hkey b fun y hy => hb ?_⟩
  · by_cases hbB : b ∈ B'
    · rw [(hc'.eq_iff b).2 hbB]
      refine hkey _ fun y hy => hB y ?_
      have h := hc.eq_of_eq _ (hkB1 _) _ hy.symm
      rw [he] at h
      rwa [hinj h]
    · obtain ⟨y, rfl⟩ : b ∈ range k' := hkB' ▸ hbB
      rw [← he, hf]
      exact ha y
  · exact ⟨k' y, (he y).symm.trans (hc.eq_of_eq _ (hkB1 _) _ hy.symm)⟩

end StatementNotions.KhovanovFlow.IsCellQuotient
