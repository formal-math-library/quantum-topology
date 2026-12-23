import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BandLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.GoodBall
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The initial level function of an action on a tree

An action of the fundamental group of a compact 3-manifold on a tree gives an open set with a
smooth function into `(0, 1)` whose levels are closed and labelled by edges, their complements by
vertices. The open set misses any set that is labelled beforehand, such as the empty set, or the
boundary when the group of every boundary component fixes a vertex.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

open Path

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- An open set in which paths with common ends are homotopic has a labelling, extending a given
one of a subset that it meets in a path connected set. -/
theorem exists_labelling_of_simple {W₀ B : Set M}
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) W₀) (root : V)
    (hB : IsPathConnected B)
    (hhom : ∀ (a b : M) (η η' : Path a b),
      (∀ t, η t ∈ B) → (∀ t, η' t ∈ B) → η.Homotopic η')
    (hW : ∀ a ∈ B ∩ W₀, ∀ b ∈ B ∩ W₀, JoinedIn (B ∩ W₀) a b) :
    ∃ L : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) B,
      ∀ x (hx : x ∈ B) (hx₀ : x ∈ W₀) p, L.toFun x hx p = L₀.toFun x hx₀ p := by
  classical
  obtain ⟨c, hc⟩ := hB.nonempty
  by_cases hne : (B ∩ W₀).Nonempty
  · obtain ⟨d, hd⟩ := hne
    have h₁ : ∀ x ∈ B, ∃ e ∈ B ∩ W₀, ∃ η : Path x e, ∀ t, η t ∈ B := fun x hx =>
      ⟨d, hd, (hB.joinedIn x hx d hd.1).somePath, (hB.joinedIn x hx d hd.1).somePath_mem⟩
    have h₂ : ∀ (a b : M), a ∈ B ∩ W₀ → b ∈ B ∩ W₀ → ∀ ζ : Path a b, (∀ t, ζ t ∈ B) →
        ∃ ζ' : Path a b, (∀ t, ζ' t ∈ B ∩ W₀) ∧ ζ.Homotopic ζ' := fun a b ha hb ζ hζ =>
      ⟨(hW a ha b hb).somePath, (hW a ha b hb).somePath_mem,
        hhom a b _ _ hζ fun t => ((hW a ha b hb).somePath_mem t).1⟩
    refine ⟨(L₀.restrict inter_subset_right).extend h₁ h₂, fun x hx hx₀ p => ?_⟩
    rw [Labelling.extend_apply _ h₁ h₂ hx (⟨hx, hx₀⟩ : x ∈ B ∩ W₀) p (Path.refl x)
      (fun _ => hx), Homotopic.Quotient.mk_refl, Homotopic.Quotient.trans_refl]
    rfl
  · have key : ∀ {x : M}, x ∈ ({c} : Set M) → x = c := fun h => h
    let L₁ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) ({c} : Set M) :=
      { toFun := fun x _ p =>
          (FundamentalGroup.fromPath
            (p.trans (Classical.choice (α := Homotopic.Quotient x₀ x) ⟨p⟩).symm))⁻¹ • root
        map_loop := fun x _ g p => by
          show _ = g⁻¹ • _
          rw [← mul_smul, ← mul_inv_rev, Homotopic.Quotient.trans_assoc]
          rfl
        map_path := fun x y hx hy p η hη => by
          obtain rfl : y = x := (key hy).trans (key hx).symm
          rw [show η = Path.refl y from
              Path.ext (funext fun t => (key (hη t)).trans (key hx).symm),
            Homotopic.Quotient.mk_refl, Homotopic.Quotient.trans_refl] }
    have h₁ : ∀ x ∈ B, ∃ e ∈ ({c} : Set M), ∃ η : Path x e, ∀ t, η t ∈ B := fun x hx =>
      ⟨c, rfl, (hB.joinedIn x hx c hc).somePath, (hB.joinedIn x hx c hc).somePath_mem⟩
    have h₂ : ∀ (a b : M), a ∈ ({c} : Set M) → b ∈ ({c} : Set M) → ∀ ζ : Path a b,
        (∀ t, ζ t ∈ B) → ∃ ζ' : Path a b, (∀ t, ζ' t ∈ ({c} : Set M)) ∧ ζ.Homotopic ζ' := by
      intro a b ha hb ζ hζ
      obtain rfl : b = a := (key hb).trans (key ha).symm
      exact ⟨Path.refl b, fun _ => ha, hhom b b _ _ hζ fun _ => (key ha).symm ▸ hc⟩
    exact ⟨L₁.extend h₁ h₂, fun x hx hx₀ => absurd ⟨x, hx, hx₀⟩ hne⟩

/-- For an action on a tree without inversions there are an open set missing the labelled set
`W₀` and a smooth function on it with values in `(0, 1)`, such that the preimage of a closed
subset of `(0, 1)` is closed and every level is labelled by edges, its complement by vertices.
`W₀` is to meet small balls in path connected sets, as the empty set and the boundary do. -/
theorem exists_initialLevel [CompactSpace M] [T2Space M] {T : SimpleGraph V} (hT : T.IsTree)
    (hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) T) {W₀ : Set M}
    (L₀ : Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) W₀)
    (hW₀ : W₀ = ∅ ∨ W₀ = (𝓡∂ 3).boundary M) :
    ∃ (U : Set M) (h : M → ℝ), IsOpen U ∧ Disjoint U W₀ ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ h U ∧ MapsTo h U (Ioo 0 1) ∧
      (∀ K : Set ℝ, IsClosed K → K ⊆ Ioo 0 1 → IsClosed {x ∈ U | h x ∈ K}) ∧
      ∀ c ∈ Ioo (0 : ℝ) 1,
        Nonempty (Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v)
          {x ∈ U | h x = c}ᶜ) ∧
        ∃ L : Labelling (fun (g : FundamentalGroup M x₀) (e : V × V) => g • e)
            {x ∈ U | h x = c},
          ∀ x hx p, T.Adj (L.toFun x hx p).1 (L.toFun x hx p).2 := by
  classical
  obtain ⟨root⟩ := hT.1.nonempty
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  choose B hBo hxB hBpc hBhom hBbd using fun x : M => exists_goodBall x
  have hBW : ∀ x : M, ∀ a ∈ B x ∩ W₀, ∀ b ∈ B x ∩ W₀, JoinedIn (B x ∩ W₀) a b := fun x => by
    rcases hW₀ with rfl | rfl
    · exact fun a ha => absurd ha.2 id
    · exact hBbd x
  choose L hL using fun x : M =>
    exists_labelling_of_simple L₀ root (hBpc x) (hBhom x) (hBW x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover B hBo
    fun x _ => mem_iUnion.2 ⟨x, hxB x⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 3) isClosed_univ
    (fun i : t => B i) (fun i => hBo i) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨pos, hpos, hposiff⟩ := exists_orientation hinv
  let D : BandData T x₀ t :=
    { dom := fun i => B i
      isOpen_dom := fun i => hBo i
      label := fun i => L i
      weight := fun i => f i
      continuous_weight := fun i => (f i).contMDiff.continuous
      weight_nonneg := fun i x => f.nonneg i x
      sum_weight := fun x => by
        rw [← finsum_eq_sum_of_fintype]
        exact f.sum_eq_one (mem_univ x)
      tsupport_subset := hf
      root := root
      isTree := hT
      preservesAdj := hadj
      pos := pos
      pos_smul := hpos
      pos_iff := hposiff }
  refine ⟨D.band, D.height, D.isOpen_band, ?_, ?_, fun x => D.height_mem_Ioo,
    fun K hK hK01 => D.isClosed_band_preimage hK hK01, fun c hc => ?_⟩
  · refine disjoint_right.2 fun x hx => D.notMem_band_of_labels_eq fun p => ?_
    refine ⟨L₀.toFun x hx p, fun i hi => ?_⟩
    simp only [BandData.labels, dif_pos (D.mem_dom_of_weight_ne hi)]
    exact hL i x _ hx p
  · intro x hx
    obtain ⟨p, e, he⟩ := id hx
    refine ContMDiffAt.contMDiffWithinAt
      (ContMDiffAt.congr_of_eventuallyEq ?_ (D.eventuallyEq_height he))
    exact (contMDiff_finsetSum fun i _ => (f i).contMDiff.mul contMDiff_const).contMDiffAt
  · obtain ⟨Le, hLe⟩ := D.exists_edgeLabelling
    exact ⟨⟨(D.exists_vertexLabelling hc).choose⟩,
      Le.restrict (fun _ hx => hx.1), fun x hx p => (hLe x hx.1 p).1⟩

end Canon
