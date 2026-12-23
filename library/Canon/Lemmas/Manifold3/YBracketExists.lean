/-
Every family of disjoint Y-graphs in an integral homology sphere has an alternating sum.
-/
import Canon.Clasper.GraphRealisation
import Canon.Lemmas.Clasper.AtlasSqueeze
import Canon.Lemmas.Clasper.StackedTrees
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.Manifold3.FiniteTypeAugmentation
import Canon.Manifold3.FiniteType

/-!
# Alternating sums of families of Y-graphs exist

Finitely many disjoint claspers have disjoint open neighbourhoods, each with an atlas of star
charts inside.  The solid tori of all of them are one framed link, so the surgeries along all
subfamilies exist; for Y-graphs in an integral homology sphere they give integral homology spheres.

## Main results

* `Clasper.GraphClasper.exists_isSurgeryTube_disjoint`: systems of solid tori with disjoint
  neighbourhoods, each in the form of an embedded smooth tube.
* `Clasper.GraphClasper.exists_isTubeSurgery_sigma`: simultaneous surgery exists.
* `Manifold3.exists_isYBracket`: the alternating sum exists.
* `Manifold3.exists_isYBracket_of_isGraphRealisation`: in the sphere every realisation of a graph
  has one.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.GraphClasper

section Family

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {ι : Type*} [Finite ι] (S : ι → GraphClasper oM γ)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Finitely many pairwise disjoint compact sets lie in pairwise disjoint open sets. -/
theorem exists_disjoint_open_superset {K : ι → Set M} (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ O : ι → Set M, (∀ i, IsOpen (O i)) ∧ (∀ i, K i ⊆ O i) ∧
      Pairwise fun i j => Disjoint (O i) (O j) := by
  classical
  cases nonempty_fintype ι
  have h : ∀ i j, ∃ V W : Set M, IsOpen V ∧ IsOpen W ∧ K i ⊆ V ∧ K j ⊆ W ∧
      (i ≠ j → Disjoint V W) := fun i j => by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => absurd hij h⟩
    · obtain ⟨V, W, hV, hW, hKV, hKW, hVW⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)
      exact ⟨V, W, hV, hW, hKV, hKW, fun _ => hVW⟩
  choose V W hV hW hKV hKW hVW using h
  refine ⟨fun i => ⋂ j, V i j ∩ W j i, fun i => isOpen_iInter_of_finite fun j =>
      (hV i j).inter (hW j i), fun i => subset_iInter fun j => subset_inter (hKV i j) (hKW j i),
    fun i j hij => ?_⟩
  exact (hVW i j hij).mono ((iInter_subset _ j).trans inter_subset_left)
    ((iInter_subset _ i).trans inter_subset_right)

/-- Disjoint claspers have systems of solid tori with disjoint neighbourhoods, each system an
embedded smooth periodic family of tubes inside its neighbourhood. -/
theorem exists_isSurgeryTube_disjoint (hd : Pairwise fun i j =>
    Disjoint (S i).carrier (S j).carrier) :
    ∃ (U : ι → Set M) (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M),
      (∀ i, (S i).IsSurgeryTube (U i) (κ i)) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
        (∀ i z p, κ i z p ∈ U i) ∧
        ∀ i, ∃ (c : ℕ) (e : Fin c ≃ Fin (S i).numEdges × Bool) (L : Knot.Link (𝓡 3) M c)
          (T : Knot.Tube L), (∀ j, T j = κ i (e j)) ∧
            ∀ j, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
              Manifold3.stdOrientationRealComplex).Preserves oM (T j) := by
  obtain ⟨O, hO, hKO, hOd⟩ :=
    exists_disjoint_open_superset (fun i => (S i).isCompact_carrier) hd
  have h : ∀ i, ∃ ends twist χ, IsAtlas oM γ (S i).leaf (S i).diskLeaf (S i).node (S i).edge
      ends twist χ ∧ ∀ c, χ c '' chartDomain c ⊆ O i := fun i => by
    obtain ⟨ends, twist, χ, hA⟩ := (S i).exists_atlas'
    obtain ⟨χ', hA', hχ'⟩ := hA.exists_isAtlas_subset (hO i) (hKO i)
    exact ⟨ends, twist, χ', hA', fun c => (hχ' c).trans inter_subset_left⟩
  choose ends twist χ hA hsub using h
  have hρ := isDiscCompression_discCompress
  refine ⟨fun i => ⋃ c, χ i c '' chartDomain c,
    fun i y => placeTube (χ i) discCompress ((ends i).symm y), fun i => ?_, fun i j hij => ?_,
    fun i z p => ?_, fun i => ?_⟩
  · refine ⟨ends i, twist i, χ i, hA i, rfl, fun x t w hw => ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact placeTube_of_norm_le_one (χ i) hρ x t hw
  · exact (hOd hij).mono (iUnion_subset (hsub i)) (iUnion_subset (hsub j))
  · exact mem_iUnion.2 ⟨_, mem_image_of_mem _
      (slotRot_stdTube_mem_chartDomain_of_norm_le_two _ p.1 (hρ.2.2.1 p.2))⟩
  · exact (hA i).exists_tube hρ

end Family

/-- Surgery along the solid tori of a finite family, lying in disjoint sets, exists in a closed
manifold. -/
theorem exists_isTubeSurgery_sigma (M : BordismB.ClosedOrientedManifold 3) {ι : Type*} [Finite ι]
    {β : ι → Type*} {U : ι → Set M.carrier} {κ : ∀ i, β i → ℝ × ℂ → M.carrier}
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (hmem : ∀ i z p, κ i z p ∈ U i)
    (hκ : ∀ i, ∃ (c : ℕ) (e : Fin c ≃ β i) (L : Knot.Link (𝓡 3) M.carrier c) (T : Knot.Tube L),
      (∀ j, T j = κ i (e j)) ∧ ∀ j, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).Preserves M.orientation (T j)) :
    ∃ N : BordismB.ClosedOrientedManifold 3,
      IsTubeSurgery M.orientation (fun p : Σ i, β i => κ p.1 p.2) N.orientation := by
  classical
  cases nonempty_fintype ι
  choose c e L T hT hTo using hκ
  let f : Fin (Fintype.card (Σ i, Fin (c i))) ≃ Σ i, Fin (c i) := (Fintype.equivFin _).symm
  let g : Fin (Fintype.card (Σ i, Fin (c i))) → ℝ × ℂ → M.carrier :=
    fun j => T (f j).1 (f j).2
  have hs : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (g j) :=
    fun j => (T (f j).1).contMDiff' (f j).2
  have hper : ∀ j t w, g j (t + 2 * Real.pi, w) = g j (t, w) :=
    fun j => (T (f j).1).periodic' (f j).2
  have hinj : ∀ j x, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (g j) x) :=
    fun j => (T (f j).1).mfderiv_injective' (f j).2
  have key : ∀ (a b : Σ i, Fin (c i)) (t t' : ℝ) (w w' : ℂ),
      T a.1 a.2 (t, w) = T b.1 b.2 (t', w') →
        a = b ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ t t' w w' h
    obtain rfl : a = b := by
      by_contra hne
      refine Set.disjoint_left.1 (hU hne) (hmem a (e a i) (t, w)) ?_
      rw [← hT]
      exact h ▸ (hT b j).symm ▸ hmem b (e b j) (t', w')
    obtain ⟨rfl, h2, h3⟩ := (T a).injective' i j t t' w w' h
    exact ⟨rfl, h2, h3⟩
  have heq : ∀ i j t t' w w', g i (t, w) = g j (t', w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := fun i j t t' w w' h => by
    obtain ⟨h1, h2, h3⟩ := key _ _ _ _ _ _ h
    exact ⟨f.injective h1, h2, h3⟩
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery M
    (Manifold3.SurgeryData.coreTube g hs hper hinj heq) (fun j => hTo _ _)
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  exact ⟨N, _, f.trans (Equiv.sigmaCongrRight e), _, _, fun j => hT _ _, hN⟩

end Clasper.GraphClasper

namespace Manifold3

variable {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}

/-- Every manifold in the alternating sum of a family of disjoint Y-graphs in `M` is
`Y_1`-equivalent to `M`, by induction on the subfamily. -/
theorem yEquivalent_isTubeSurgery_subfamily
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {U : Fin d → Set M.carrier} {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier}
    {W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3}
    (hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j))
    (hT : ∀ s : Finset (Fin d), Clasper.IsTubeSurgery M.orientation
      (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) (W s).orientation)
    (s : Finset (Fin d)) : Clasper.YEquivalent 1 M (W s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hemp : IsEmpty (Σ i : ((∅ : Finset (Fin d)) : Type), Fin (S i).numEdges × Bool) :=
      ⟨fun p => Finset.notMem_empty _ p.1.2⟩
    exact Relation.EqvGen.rel _ _
      (Or.inr ((Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hT ∅)))
  | insert i s his ih =>
    obtain ⟨j, S', U', κ', hjc, hS', -, hst⟩ := Clasper.exists_stage_family S
      (fun i => (hS i).2) hU s (Function.Embedding.punit i) (fun _ => his) (hT s)
    let hu : Unique ↥({PUnit.unit} : Finset PUnit.{1}) :=
      { default := ⟨PUnit.unit, Finset.mem_singleton_self _⟩
        uniq := fun u => Subtype.ext (Subsingleton.elim _ _) }
    have hY : (S' PUnit.unit).IsYGraph :=
      ⟨(hS' _).1.trans (hS i).1.1, (hS' _).2.1.trans (hS i).1.2.1,
        (hS' _).2.2.1.trans (hS i).1.2.2.1, by
          rw [(hS' _).2.2.2.1]
          exact (hS i).1.2.2.2.image j (hjc.mono fun x hx => Set.mem_iUnion.2
            ⟨PUnit.unit, (hS i).2.carrier_subset_tube hx⟩)⟩
    have hc : ∀ k, k ∈ insert i s ↔
        k ∈ s ∨ ∃ u ∈ ({PUnit.unit} : Finset PUnit.{1}), Function.Embedding.punit i u = k := by
      intro k
      rw [Finset.mem_insert]
      constructor
      · rintro (rfl | h)
        · exact Or.inr ⟨PUnit.unit, Finset.mem_singleton_self _, rfl⟩
        · exact Or.inl h
      · rintro (h | ⟨u, -, rfl⟩)
        · exact Or.inr h
        · exact Or.inl rfl
    have hR : (S' PUnit.unit).IsSurgeryResult (W (insert i s)).orientation := by
      refine ⟨U' _, κ' _, (hS' _).2.2.2.2, ?_⟩
      exact (Clasper.isTubeSurgery_reindex_iff
        (κ := fun p : (Σ u : (({PUnit.unit} : Finset PUnit.{1}) : Type),
          Fin (S' u).numEdges × Bool) => κ' p.1 p.2)
        (Equiv.uniqueSigma
          (fun u : (({PUnit.unit} : Finset PUnit.{1}) : Type) =>
            Fin (S' u).numEdges × Bool)).symm).2
        (hst {PUnit.unit} (insert i s) hc (hT (insert i s)))
    exact Relation.EqvGen.trans _ _ _ ih
      (Relation.EqvGen.rel _ _ (Or.inl ⟨S' PUnit.unit, hY.2.2.2,
        (Clasper.GraphClasper.isAllowable_iff_of_isConnected hY.2.2.2).2
          ⟨hY.2.2.1, by rw [hY.1]; exact Nat.one_pos⟩, hY.1, hR⟩))

/-- **The alternating sum of a family of disjoint Y-graphs in an integral homology sphere
exists.** -/
theorem exists_isYBracket (R : Type*) [CommRing R]
    (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    (hY : ∀ i, (S i).IsYGraph)
    (hd : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier) :
    ∃ κ x, IsYBracket R S κ x := by
  obtain ⟨U, κ, hκ, hU, hmem, hT⟩ := Clasper.GraphClasper.exists_isSurgeryTube_disjoint S hd
  have hW : ∀ s : Finset (Fin d), ∃ N : BordismB.ClosedOrientedManifold 3,
      Clasper.IsTubeSurgery M.orientation
        (fun p : (Σ i : s, Fin (S i).numEdges × Bool) => κ p.1 p.2) N.orientation := fun s =>
    Clasper.GraphClasper.exists_isTubeSurgery_sigma M (U := fun i : s => U i)
      (κ := fun (i : s) => κ i) (fun i j hij => hU fun h => hij (Subtype.ext h))
      (fun i => hmem i) fun i => hT i
  choose W hW using hW
  have hS : ∀ i, (S i).IsYGraph ∧ (S i).IsSurgeryTube (U i) (κ i) := fun i => ⟨hY i, hκ i⟩
  exact ⟨κ, _, U, W, fun s => (yEquivalent_isTubeSurgery_subfamily hS hU hW s
    ).isIntegralHomologySphere_iff.1 hM, hS, hU, hW, rfl⟩

/-- An oriented manifold diffeomorphic to the three-sphere is an integral homology sphere. -/
theorem isIntegralHomologySphere_of_diffeomorphic_sphere
    (h : M.orientation.Diffeomorphic (Manifold.sphereOrientation 3)) :
    IsIntegralHomologySphere (𝓡 3) M.carrier :=
  h.elim fun f _ => Clasper.isIntegralHomologySphere_of_homeomorph
    (P := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
            orientation := Manifold.sphereOrientation 3 }) (Q := M) f.toHomeomorph.symm
    isIntegralHomologySphere_unitSphere

/-- **Every realisation of a trivalent graph in the three-sphere has an alternating sum.** -/
theorem exists_isYBracket_of_isGraphRealisation (R : Type*) [CommRing R]
    (h : M.orientation.Diffeomorphic (Manifold.sphereOrientation 3))
    {D : Jacobi.Diagram (Fin d) Empty}
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    (hS : Clasper.IsGraphRealisation D S) :
    ∃ κ x, IsYBracket R S κ x :=
  exists_isYBracket R (isIntegralHomologySphere_of_diffeomorphic_sphere h) hS.1 hS.2.1

end Manifold3

end
