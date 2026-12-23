/-
Finiteness of the relative cohomology of a family of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Along
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.StatementNotions.OpenModuli.ClosedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Annulus
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.TotalSpace
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.FiniteResolution

/-!
# Finiteness of the cohomology of surfaces with open and closed boundaries

The cohomology of a family of surfaces relative to its outgoing open collars is finitely generated
and has a free resolution.

## Main statements

* `StatementNotions.OpenModuli.OpenClosedFamily.finite_relCohomology`
* `StatementNotions.OpenModuli.OpenClosedFamily.nonempty_res`
-/

open ChainFactorization Set Topology Filter
open LinearMap (ker)
open scoped Manifold

universe u

namespace StatementNotions.OpenModuli

variable {c o : ℕ}

theorem continuous_collarRadius (i : Fin c ⊕ Fin o) : Continuous (collarRadius i) := by
  rcases i with i | i
  · exact (continuous_subtype_val.sub continuous_const).norm
  · exact continuous_subtype_val.norm

/-- The part of a collar between two radii is compact. -/
theorem isCompact_collarRadius_mem_Icc (i : Fin c ⊕ Fin o) {r s : ℝ} (hr : 1 < r) (hs : s < 8) :
    IsCompact {z : collar i | collarRadius i z ∈ Icc r s} := by
  have h : IsCompact {x : EuclideanHalfSpace 2 | collarRadius i x ∈ Icc r s} := by
    have hc : IsClosedEmbedding (Subtype.val : EuclideanHalfSpace 2 → Plane) :=
      IsClosed.isClosedEmbedding_subtypeVal
        (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
    have key : ∀ p : Plane,
        IsCompact {x : EuclideanHalfSpace 2 | ‖x.1 - p‖ ∈ Icc r s} := fun p => by
      refine hc.isCompact_preimage (K := {x | ‖x - p‖ ∈ Icc r s}) ?_
      exact (isCompact_closedBall p s).of_isClosed_subset (isClosed_Icc.preimage (by fun_prop))
        fun x hx => mem_closedBall_iff_norm.2 hx.2
    rcases i with i | i
    · exact key !₂[9, 0]
    · simpa [collarRadius] using key 0
  rw [Subtype.isCompact_iff]
  convert h using 1
  ext x
  exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz,
    fun hx => ⟨⟨x, hr.trans_le hx.1, hx.2.trans_lt hs⟩, hx, rfl⟩⟩

/-- A closed part of a collar whose rest is compact has a closed image, if the collar runs out of
the surface. -/
theorem isClosed_image_collar {M : Type*} [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M]
    {i : Fin c ⊕ Fin o} {f : collar i → M} (hf : Continuous f) {l : Filter (collar i)}
    (hl : Tendsto f l (cocompact M)) {Q : Set (collar i)} (hQ : IsClosed Q)
    (hQl : cocompact (collar i) ⊓ 𝓟 Q ≤ l) : IsClosed (f '' Q) := by
  have h := isClosed_exists_eq (B := Unit) (c := fun _ => f) (hf.comp continuous_snd) hQ hQl
    (.of_forall fun _ _ _ => rfl) fun _ => hl
  exact h.preimage (Continuous.prodMk_right ())

namespace OpenClosedFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

instance (X : OpenClosedFamily α β n) : LocallyCompactSpace X.carrier :=
  Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)

theorem hasParts_incoming (X : OpenClosedFamily α β n) (b : ExtendedSimplex n)
    (i : Fin α.numClosed ⊕ Fin α.numOpen) :
    HasParts (X.incoming i b) {z | collarRadius i z ≤ 3} := by
  have hi := (X.isCollar_incoming i).1.isOpenEmbedding b
  have hr : Continuous fun z : collar i => collarRadius i z :=
    (continuous_collarRadius i).comp continuous_subtype_val
  refine hasParts_collar i hi (isClosed_le hr continuous_const) fun Q hQ hQ' =>
    isClosed_image_collar hi.continuous (X.tendsto_incoming i b) hQ' fun S hS => ?_
  obtain ⟨T, hT, hTS⟩ := hS
  obtain ⟨s, hs, hsT⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hT
  refine mem_inf_principal.2 (mem_of_superset
    (isCompact_collarRadius_mem_Icc i hs (by norm_num : (3 : ℝ) < 8)).compl_mem_cocompact ?_)
  exact fun z hz hrz => hTS (hsT ⟨z.2.1, not_le.1 fun h => hz ⟨h, hQ hrz⟩⟩)

theorem hasParts_outgoing (X : OpenClosedFamily α β n) (b : ExtendedSimplex n)
    (j : Fin β.numClosed ⊕ Fin β.numOpen) :
    HasParts (X.outgoing j b) {z | 7 / 2 ≤ collarRadius j z} := by
  have hi := (X.isCollar_outgoing j).1.isOpenEmbedding b
  have hr : Continuous fun z : collar j => collarRadius j z :=
    (continuous_collarRadius j).comp continuous_subtype_val
  refine hasParts_collar j hi (isClosed_le continuous_const hr) fun Q hQ hQ' =>
    isClosed_image_collar hi.continuous (X.tendsto_outgoing j b) hQ' fun S hS => ?_
  obtain ⟨T, hT, hTS⟩ := hS
  obtain ⟨s, hs, hsT⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hT
  refine mem_inf_principal.2 (mem_of_superset
    (isCompact_collarRadius_mem_Icc j (by norm_num : (1 : ℝ) < 7 / 2) hs).compl_mem_cocompact ?_)
  exact fun z hz hrz => hTS (hsT ⟨not_le.1 fun h => hz ⟨hQ hrz, h⟩, z.2.2⟩)

/-- The cohomology of a surface is finitely generated, also relative to a part with finitely many
components. -/
theorem finite_relCohomology_of_joinedIn (X : OpenClosedFamily α β n) {A F : Set X.carrier}
    (hF : F.Finite) (hFA : ∀ x ∈ A, ∃ y ∈ F, JoinedIn A x y) :
    Module.Finite ℤ (ker (relCoboundary A)) ∧
      Module.Finite ℤ (relCocycles A ⧸ LinearMap.range (relCoboundary A)) := by
  let b : ExtendedSimplex n := Classical.arbitrary _
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) _
  let I := (Fin α.numClosed ⊕ Fin α.numOpen) ⊕ (Fin β.numClosed ⊕ Fin β.numOpen)
  let D : I → Set X.carrier := Sum.elim (fun i => X.incoming i b '' {z | collarRadius i z ≤ 3})
    fun j => X.outgoing j b '' {z | 7 / 2 ≤ collarRadius j z}
  let O : I → Set X.carrier := Sum.elim (fun i => X.incoming i b '' {z | collarRadius i z < 2})
    fun j => X.outgoing j b '' {z | 4 < collarRadius j z}
  have hD : ∀ e e', e ≠ e' → Disjoint (D e) (D e') := by
    have h : ∀ i j, Disjoint (D (.inl i)) (D (.inr j)) := fun i j => by
      refine disjoint_left.2 ?_
      rintro x ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      have h1 := X.radius_le_radius i j b z w e.symm
      have h2 : collarRadius i z ≤ 3 := hz
      have h3 : 7 / 2 ≤ collarRadius j w := hw
      linarith
    rintro (k | k) (l | l) hkl
    · refine disjoint_left.2 ?_
      rintro x ⟨z, -, rfl⟩ ⟨w, -, e⟩
      exact X.incoming_ne l k (fun h => hkl (by rw [h])) b w z e
    · exact h k l
    · exact (h l k).symm
    · refine disjoint_left.2 ?_
      rintro x ⟨z, -, rfl⟩ ⟨w, -, e⟩
      exact X.outgoing_ne l k (fun h => hkl (by rw [h])) b w z e
  have hparts : ∀ e : I, ∃ E C : Bool → Set X.carrier, (∀ s, IsOpen (E s) ∧ IsPathConnected (E s) ∧
      IsRelSimplyConnected (E s) ∧ C s ⊆ E s ∧ IsClosed (C s) ∧ C s ⊆ D e) ∧
      (∀ x ∈ O e, ∃ s, x ∈ interior (C s)) ∧ ∃ G : Set X.carrier, G.Finite ∧
        ∀ x ∈ C true ∩ C false, ∃ y ∈ G, JoinedIn (E true ∩ E false) x y := by
    rintro (i | j)
    · obtain ⟨E, C, h, h', h''⟩ := X.hasParts_incoming b i
      refine ⟨E, C, h, fun x hx => h' x (image_mono (interior_maximal ?_ ?_) hx), h''⟩
      · exact ofPred_subset_ofPred.2 fun z hz => by linarith
      · exact isOpen_lt ((continuous_collarRadius i).comp continuous_subtype_val) continuous_const
    · obtain ⟨E, C, h, h', h''⟩ := X.hasParts_outgoing b j
      refine ⟨E, C, h, fun x hx => h' x (image_mono (interior_maximal ?_ ?_) hx), h''⟩
      · exact ofPred_subset_ofPred.2 fun z hz => by linarith
      · exact isOpen_lt continuous_const ((continuous_collarRadius j).comp continuous_subtype_val)
  choose E C hEC hO G hG hGj using hparts
  refine finite_relCohomology_of_parts
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2) X.carrier)
    (κ := I × Bool) (E := fun k => E k.1 k.2) (C := fun k => C k.1 k.2)
    (fun k => (hEC k.1 k.2).1) (fun k => (hEC k.1 k.2).2.1) (fun k => (hEC k.1 k.2).2.2.1)
    (fun k => (hEC k.1 k.2).2.2.2.1) (fun k => (hEC k.1 k.2).2.2.2.2.1) ?_ ?_ hF hFA
  · rintro ⟨e, s⟩ ⟨e', s'⟩ h
    by_cases he : e = e'
    · subst he
      refine ⟨G e, hG e, fun x hx => ?_⟩
      cases s <;> cases s'
      · exact (h rfl).elim
      · rw [inter_comm]
        exact hGj e x hx.symm
      · exact hGj e x hx
      · exact (h rfl).elim
    · exact ⟨∅, finite_empty, fun x hx => (disjoint_left.1 (hD e e' he) ((hEC e s).2.2.2.2.2 hx.1)
        ((hEC e' s').2.2.2.2.2 hx.2)).elim⟩
  · refine (X.isCompact_core b).of_isClosed_subset
      (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl (compl_subset_compl.2 ?_)
    have h : ∀ e, O e ⊆ ⋃ k : I × Bool, interior (C k.1 k.2) := fun e x hx =>
      let ⟨s, hs⟩ := hO e x hx
      mem_iUnion.2 ⟨(e, s), hs⟩
    exact union_subset (iUnion_subset fun i => h (.inl i)) (iUnion_subset fun j => h (.inr j))

/-- The cohomology of a member of a family relative to its outgoing open collars is finitely
generated. -/
theorem finite_relCohomology (X : OpenClosedFamily α β n) (b : ExtendedSimplex n) :
    Module.Finite ℤ (ker (relCoboundary {x | (b, x) ∈ X.outgoingPart})) ∧
      Module.Finite ℤ (relCocycles {x | (b, x) ∈ X.outgoingPart} ⧸
        LinearMap.range (relCoboundary {x | (b, x) ∈ X.outgoingPart})) := by
  refine X.finite_relCohomology_of_joinedIn
    (finite_range fun k => X.outgoing (.inr k) b (Classical.arbitrary halfAnnulus)) ?_
  rintro x ⟨k, z, hz⟩
  obtain rfl : X.outgoing (.inr k) b z = x := hz
  have ho := (X.isCollar_outgoing (.inr k)).1.isOpenEmbedding b
  have : PathConnectedSpace (collar (.inr k : Fin β.numClosed ⊕ Fin β.numOpen)) :=
    inferInstanceAs (PathConnectedSpace halfAnnulus)
  refine ⟨_, ⟨k, rfl⟩, ((isPathConnected_range ho.continuous).joinedIn _ ⟨z, rfl⟩ _
    ⟨_, rfl⟩).mono ?_⟩
  rintro _ ⟨w, rfl⟩
  exact ⟨k, w, rfl⟩

/-- The cohomology of a surface is finitely generated. -/
theorem finite_cohomology (X : OpenClosedFamily α β n) :
    Module.Finite ℤ (ker (relCoboundary (∅ : Set X.carrier))) ∧ Module.Finite ℤ
      (relCocycles (∅ : Set X.carrier) ⧸ LinearMap.range (relCoboundary (∅ : Set X.carrier))) :=
  X.finite_relCohomology_of_joinedIn finite_empty fun _ h => h.elim

/-- The cohomology of a family of surfaces relative to the outgoing open collars has a free
resolution. -/
theorem nonempty_res (X : OpenClosedFamily α β n) :
    Nonempty (DetCohomology.Res (relCoboundary X.outgoingPart)) := by
  have b : ExtendedSimplex n := Classical.arbitrary _
  obtain ⟨h0, h1⟩ := X.finite_relCohomology b
  have : IsAddTorsionFree (relFunctions {x | (b, x) ∈ X.outgoingPart}) :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.1 inferInstance
  obtain ⟨a⟩ := nonempty_res_of_finite (d := relCoboundary {x | (b, x) ∈ X.outgoingPart})
  exact ⟨(DetCohomology.exists_push_eq (X.isQuis_fibreMap b) a).choose⟩

end OpenClosedFamily

end StatementNotions.OpenModuli
