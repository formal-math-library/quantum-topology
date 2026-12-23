/-
The dependence of a cut short loop on the element of the basis.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Loop

/-!
# A cut short loop as a term of the derivative of its form

Times the coefficient of the Laplacian, the integrand of a short loop cut at the element `r` of
the basis is one constant times the summand of `r` in the top form
`∑ (-1)^(n + (n+1) deg r) χ_r ∧ χ^r` at the vertex, times the other factors.

* `QuantisationTheory.BVBFV.exists_laplacianSign_mul_loopIntegrand`: the identity.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {k : ℕ}
  {V : Interaction n M ι} {l : List (G.variables ι).Point} {v : Fin k}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The slots off the loop at one element of the basis are those at every other. -/
theorem loopSlots_append_restSlots_perm (y : LoopConfiguration V l v) (r₀ r : G.Res) :
    ((y.loopSlots ++ restSlots y r₀).map (cutSlot V y.component r)).Perm
      (graphSlots V G y.monomial (cutList l y.component r) (y.cut r)) := by
  have hinj : Function.Injective (cutSlot V (G := G) (l := l) (τ := y.monomial) y.component r) :=
    cutSlot_injective
  have hmem : ∀ (r' : G.Res) t,
      cutSlot V y.component r' t ∈
          graphSlots V G y.monomial (cutList l y.component r') (y.cut r') ↔
        ∀ h, t = Sum.inr h → (HalfEdge.hasFactor y.joins h ||
          decide (h = Sum.inl ⟨v, y.finish⟩)) = true := by
    intro r' t
    rw [mem_graphSlots_iff]
    rcases t with (u | b) | h
    · exact iff_of_true (fun h e => by cases e) (fun h e => by cases e)
    · exact iff_of_true (fun h e => by cases e) (fun h e => by cases e)
    · refine ⟨fun H h' e => ?_, fun H h' e => ?_⟩ <;> cases e
      · rw [← y.hasFactor_cut r' h]
        exact H _ rfl
      · exact (y.hasFactor_cut r' h).trans (H h rfl)
  refine (List.perm_ext_iff_of_nodup (List.Nodup.map hinj ?_) (nodup_graphSlots _)).mpr fun s => ?_
  · refine List.Nodup.append ?_ (((nodup_graphSlots _).map (Equiv.injective _)).filter _)
      fun s hs hs' => (mem_restSlots.mp hs').2 hs
    simp [LoopConfiguration.loopSlots, Ne.symm y.cuttable.ne]
  obtain ⟨t, rfl⟩ := (cutSlotEquiv V y.monomial y.component r).surjective s
  rw [cutSlotEquiv_apply, List.mem_map_of_injective hinj, List.mem_append, mem_restSlots]
  constructor
  · rintro (h | h)
    · exact y.mem_graphSlots_cut_of_loopSlots r h
    · exact (hmem r t).mpr ((hmem r₀ t).mp h.1)
  · intro h
    by_cases hs : t ∈ y.loopSlots
    · exact Or.inl hs
    · exact Or.inr ⟨(hmem r₀ t).mpr ((hmem r t).mp h), hs⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The integrand of a cut loop** times the coefficient of the Laplacian: one constant of the
configuration times the sign of the summand of `r` and the product with that summand in front. -/
theorem exists_laplacianSign_mul_loopIntegrand (hdeg : ∀ r, G.deg r ≤ n + 1)
    (y : LoopConfiguration V l v) (r₀ : G.Res) :
    ∃ C : ℝ, ∀ (r : G.Res) (z : Fin k → M) (yb : Fin (boundaryCount G l) → N)
      (w : Fin (k * (n + 1) + boundaryCount G l * n) →
        ConfigurationVector n k (boundaryCount G l)),
      ((laplacianSign G r : ℤ) : ℂ) * loopIntegrand y r z yb w =
        ((C * ((-1) ^ (n + (n + 1) * G.deg r) * wedgeValue
          (⟨n + 1, wedgeForm (n + 1)
            [cutFormA z yb (Sum.inl ⟨v, y.start⟩ : HalfEdge V G y.monomial l) r,
              cutFormB z yb (Sum.inl ⟨v, y.finish⟩ : HalfEdge V G y.monomial l) r]⟩ ::
            ⟨V.coeffDegree (y.monomial v),
              (V.coeffAt (y.monomial v) (z v)).2.compContinuousLinearMap (bulkProjection n v)⟩ ::
            (restSlots y r₀).map (slotHom y.joins z yb)) w) : ℝ) : ℂ) := by
  classical
  set φ : ℤ × Option (ℤ × ℕ) → ℤ × Option (ℤ × ℕ) :=
    fun d => (d.1, d.2.map fun p => (p.1, p.2 + 2))
  set D := k * (n + 1) + boundaryCount G l * n
  set tail : List (ℤ × Option (ℤ × ℕ)) := ((V.coeffDegree (y.monomial v) : ℤ), none) ::
    (restSlots y r₀).map fun s => φ (slotData y.joins s)
  refine ⟨signValue (sortingSign (keyed slotItemDegree (frontKey y r₀)
      (actionSlots V G y.monomial l)) *
    (((D : ℤ) + 1).negOnePow * dataSign (D : ℤ) (((n : ℤ) + 1, none) :: tail))),
    fun r z yb w => ?_⟩
  set hc := boundaryCount_relabel
    (boundaryPositions_cutList (G := G) (l := l) (j := y.component) (r := r))
  set L := (y.loopSlots ++ restSlots y r₀).map (cutSlot V y.component r) with hL
  set κ : GraphSlot V G y.monomial (cutList l y.component r) → ℕ :=
    fun s => frontKey y r₀ ((cutSlotEquiv V y.monomial y.component r).symm s)
  have hkey : ∀ s, κ (cutSlot V y.component r s) = frontKey y r₀ s := fun s => by
    simp [κ, ← cutSlotEquiv_apply]
  have hflat : L.flatMap (slotBlock (y.cut r)) =
      (y.loopSlots ++ (restSlots y r₀).flatMap (slotBlock y.joins)).map
        (cutSlot V y.component r) := by
    rw [hL, List.map_append, List.flatMap_append, List.map_append, List.flatMap_map,
      List.flatMap_map, List.map_flatMap,
      List.flatMap_congr fun s hs => y.slotBlock_cut_of_mem r hs]
    exact congrArg₂ (· ++ ·) (List.map_eq_flatMap.symm) (List.flatMap_congr fun s hs =>
      y.slotBlock_cut_of_notMem r (mem_restSlots.mp hs).2)
  have hpair : (L.flatMap (slotBlock (y.cut r))).Pairwise fun s s' => κ s < κ s' := by
    rw [hflat, List.pairwise_map]
    simp only [hkey]
    exact pairwise_frontKey y r₀
  have hs' : ∀ t, t ∉ y.loopSlots → ∀ h, t = Sum.inr h →
      y.cut r (cutRelabel V y.component r h) =
        Sum.map (cutRelabel V y.component r) (cutPosition l y.component r) (y.joins h) :=
    fun t ht h e => cutGraph_of_ne
      (fun e' => ht (by rw [e, e']; simp [LoopConfiguration.loopSlots]))
      fun e' => ht (by rw [e, e']; simp [LoopConfiguration.loopSlots])
  have hsort : sortingSign (keyed slotItemDegree κ
      (actionSlots V G y.monomial (cutList l y.component r))) =
        sortingSign (keyed slotItemDegree (frontKey y r₀) (actionSlots V G y.monomial l)) := by
    rw [actionSlots_cutList]
    simp only [keyed, List.map_map, Function.comp_def]
    exact congrArg sortingSign (List.map_congr_left fun s _ => by
      rw [slotItemDegree_cutSlot, hkey])
  set y' := yb ∘ Fin.cast hc with hy'
  have hy₀ : y' ∘ Fin.cast hc.symm = yb := funext fun b => by simp [y']
  have hdata : L.map (slotData (y.cut r)) =
      [((G.deg r : ℤ), some (1 - (G.deg r : ℤ), 1)),
        (((n + 1 - G.deg r : ℕ) : ℤ), some ((G.deg r : ℤ) - 2, 0))] ++ tail := by
    rw [hL, List.map_append, List.map_append, List.map_map, List.map_map]
    simp only [LoopConfiguration.loopSlots, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, tail]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons rfl ?_))
    · simp only [Function.comp_apply, slotData, cutSlot, slotTransport, Sum.map_inr, slotDegree,
        slotPosition]
      rw [show y.cut r (relabel V boundaryPositions_cutList block_cutList y.monomial _) =
        Sum.inr (Fin.succ 0) from cutGraph_left]
      rfl
    · simp only [Function.comp_apply, slotData, cutSlot, slotTransport, Sum.map_inr, slotDegree,
        slotPosition]
      rw [show y.cut r (relabel V boundaryPositions_cutList block_cutList y.monomial _) =
        Sum.inr 0 from cutGraph_right y.cuttable.ne]
      rfl
    · refine List.map_congr_left fun s hs => ?_
      rw [Function.comp_apply, cutSlot,
        slotData_relabel _ _ s (hs' _ (mem_restSlots.mp hs).2) fun a _ => rfl]
      simp [φ, slotData, cutPosition, Function.comp_def]
  have hforms : (L.map (slotFactor (y.cut r) z y')).map Prod.fst =
      (cutFormA z yb (Sum.inl ⟨v, y.start⟩ : HalfEdge V G y.monomial l) r ::
        cutFormB z yb (Sum.inl ⟨v, y.finish⟩ : HalfEdge V G y.monomial l) r ::
        ⟨V.coeffDegree (y.monomial v),
          (V.coeffAt (y.monomial v) (z v)).2.compContinuousLinearMap (bulkProjection n v)⟩ ::
        (restSlots y r₀).map (slotHom y.joins z yb)).map (·.comp (configurationCast n k hc)) := by
    rw [List.map_map, show Prod.fst ∘ slotFactor (y.cut r) z y' = slotHom (y.cut r) z y' from rfl,
      hL, List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_cons,
      List.map_map, List.map_map, List.map_map]
    simp only [LoopConfiguration.loopSlots, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append]
    refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons rfl ?_))
    · rw [Function.comp_apply, show cutSlot V y.component r (Sum.inr (Sum.inl ⟨v, y.start⟩)) =
          Sum.inr (cutRelabel V y.component r (Sum.inl ⟨v, y.start⟩)) from rfl,
        slotHom_leaf (P := y.cut r) cutGraph_left rfl, residualForm_cutList_one]
      rfl
    · rw [Function.comp_apply, show cutSlot V y.component r (Sum.inr (Sum.inl ⟨v, y.finish⟩)) =
          Sum.inr (cutRelabel V y.component r (Sum.inl ⟨v, y.finish⟩)) from rfl,
        slotHom_leaf (P := y.cut r) (cutGraph_right y.cuttable.ne) rfl]
      exact (congrArg (fun a : HomForm _ => a.comp _)
        (residualForm_cutList_zero y.component r _)).trans rfl
    · refine List.map_congr_left fun s hs => ?_
      show slotHom (y.cut r) z y' (cutSlot V y.component r s) = _
      rw [slotHom_relabel _ _ y.block_of_leaf _ (hs' _ (mem_restSlots.mp hs).2)
        (fun a _ => rfl), hy₀]
      rfl
  have hdim : k * (n + 1) + boundaryCount G (cutList l y.component r) * n = D := by rw [hc]
  have hdsign : (laplacianSign G r) * dataSign (D : ℤ)
      ([((G.deg r : ℤ), some (1 - (G.deg r : ℤ), 1)),
        (((n + 1 - G.deg r : ℕ) : ℤ), some ((G.deg r : ℤ) - 2, 0))] ++ tail) =
      ((n : ℤ) + ((n : ℤ) + 1) * (G.deg r : ℤ)).negOnePow *
        (((D : ℤ) + 1).negOnePow * dataSign (D : ℤ) (((n : ℤ) + 1, none) :: tail)) := by
    have h := dataSign_insert_pair (D : ℤ) [] tail (G.deg r : ℤ) ((n + 1 - G.deg r : ℕ) : ℤ)
      (1 - (G.deg r : ℤ)) ((G.deg r : ℤ) - 2) ?_
    · simp only [List.nil_append, List.map_nil, List.sum_nil] at h
      simp only [List.cons_append, List.nil_append]
      rw [h, show (G.deg r : ℤ) + ((n + 1 - G.deg r : ℕ) : ℤ) = (n : ℤ) + 1 by
        rw [Nat.cast_sub (hdeg r)]; push_cast; ring, laplacianSign, ← mul_assoc, ← mul_assoc,
        ← Int.negOnePow_add, ← Int.negOnePow_add]
      congr 1
      refine (Int.negOnePow_eq_iff _ _).mpr ⟨-(D : ℤ) - 1 - (n : ℤ) * G.deg r, ?_⟩
      simp [degreeTotal, dataItems]
      ring
    · intro p hp
      rw [List.nil_append, dataItems_cons] at hp
      obtain ⟨d, hd, hdp⟩ := List.mem_filterMap.mp hp
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hd
      simp only [φ] at hdp
      obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hdp
      exact Nat.le_add_left 2 _
  rw [loopIntegrand, graphIntegrand_eq_ofReal,
    graphIntegrand_eq_signedProduct (y.isGraph_cut r) hdeg κ
      (loopSlots_append_restSlots_perm y r₀ r) hpair z y' _ _,
    hsort, signedProduct, parameterSign_eq_dataSign, List.map_map,
    show factorData ∘ slotFactor (y.cut r) z y' = slotData (y.cut r) from rfl, hdata,
    show ((k * (n + 1) + boundaryCount G (cutList l y.component r) * n : ℕ) : ℤ) = (D : ℤ) from
      congrArg Nat.cast hdim,
    hforms, wedgeValue_map_comp, wedgeValue_congr_cast _ hdim.symm, configurationCast_cast,
    ← negOnePow_cutWeight (n := n), ← Complex.ofReal_intCast, ← Complex.ofReal_mul]
  have hmerge := wedgeValue_merge []
    (⟨V.coeffDegree (y.monomial v),
      (V.coeffAt (y.monomial v) (z v)).2.compContinuousLinearMap (bulkProjection n v)⟩ ::
      (restSlots y r₀).map (slotHom y.joins z yb))
    (cutFormA z yb (Sum.inl ⟨v, y.start⟩ : HalfEdge V G y.monomial l) r)
    (cutFormB z yb (Sum.inl ⟨v, y.finish⟩ : HalfEdge V G y.monomial l) r)
    (show G.deg r + (n + 1 - G.deg r) = n + 1 from Nat.add_sub_cancel' (hdeg r)) w
  rw [List.nil_append, List.nil_append] at hmerge
  rw [hmerge]
  congr 1
  have hds' := congrArg signValue hdsign
  simp only [signValue_mul] at hds'
  simp only [signValue_mul]
  rw [show ((laplacianSign G r : ℤ) : ℝ) = signValue (laplacianSign G r) from rfl]
  linear_combination (signValue (sortingSign (keyed slotItemDegree (frontKey y r₀)
      (actionSlots V G y.monomial l))) * wedgeValue
        (⟨n + 1, wedgeForm (n + 1)
          [cutFormA z yb (Sum.inl ⟨v, y.start⟩ : HalfEdge V G y.monomial l) r,
            cutFormB z yb (Sum.inl ⟨v, y.finish⟩ : HalfEdge V G y.monomial l) r]⟩ ::
          ⟨V.coeffDegree (y.monomial v),
            (V.coeffAt (y.monomial v) (z v)).2.compContinuousLinearMap (bulkProjection n v)⟩ ::
          (restSlots y r₀).map (slotHom y.joins z yb)) w) * hds'

end QuantisationTheory.BVBFV
