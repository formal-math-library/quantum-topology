/-
The relations of the nodes are exact on the atlas of the flags.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Hyperplane.FullFlag
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.ChainSpans
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.ChernWeil.PowerSums
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.NodeRelations
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.WordModel

/-!
# The relations of the nodes are exact

The lines of the chain of a node and its line off the node below span what the lines of the chain
below span; with full flags the chain of the last node and a last line span the block, as the
constant lines do.  So the power sums of their curvatures agree up to exact forms, and the
relation of every node is exact.

* `HodgeRiemann.Configuration.IsValid.classMap_nodeRelation_mem_exactIdeal`
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace HodgeRiemann

namespace ChartAtlas.LineField

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d) {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- A constant line. -/
def const (v : F) (hv : v ≠ 0) : X.LineField F where
  vec _ _ := v
  contDiff_vec _ := contDiff_const
  ne_zero _ _ := hv
  exists_factor _ _ _ _ :=
    ⟨fun _ => 1, contDiffAt_const, Filter.Eventually.of_forall fun _ => (one_smul ℂ v).symm⟩

variable {X}

/-- A constant line has curvature zero. -/
theorem curvature_const (v : F) (hv : v ≠ 0) : (const X v hv).curvature = 0 := by
  funext σ z
  change Form.extD (dcForm fun _ => Real.log (‖v‖ ^ 2)) z = 0
  rw [show (dcForm fun _ : Fin d → ℂ => Real.log (‖v‖ ^ 2)) = fun _ => (0 : Form d) from
    funext fun y => by rw [dcForm, fderiv_fun_const]; exact map_zero _]
  exact Form.extD_const 0

end ChartAtlas.LineField

/-- Equal spans of functions give equal spans in the Euclidean space. -/
theorem span_range_toLp_eq {X α β : Type*} {f : α → X → ℂ} {g : β → X → ℂ}
    (h : Submodule.span ℂ (Set.range f) = Submodule.span ℂ (Set.range g)) :
    Submodule.span ℂ (Set.range fun a => (WithLp.toLp 2 (f a) : EuclideanSpace ℂ X)) =
      Submodule.span ℂ (Set.range fun b => (WithLp.toLp 2 (g b) : EuclideanSpace ℂ X)) := by
  have key := congrArg
    (Submodule.map ((WithLp.linearEquiv 2 ℂ (X → ℂ)).symm.toLinearMap)) h
  rwa [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp] at key

namespace Configuration

open ChartAtlas

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V}
  [Nonempty c.PickIndex] (h : c.IsValid) (hn : c.IsNested)

theorem IsValid.classMap_nodeRoot (a : Fin c.numNodes) :
    classMap (h.nodeClasses hn) (h.nodeClasses_mem hn) (c.nodeRoot a) =
      -(h.nodeStep hn a).line.curvatureClass := by
  refine Subtype.ext ?_
  rw [nodeRoot, map_sub]
  simp only [AddSubgroupClass.coe_sub, NegMemClass.coe_neg, classMap_X, classMap_nodeClass,
    LineField.curvatureClass]
  rw [h.curvature_nodeStep_line hn a]
  have : (h.optBundle hn (c.nodeBlock a) (c.up a)).curvature =
      (c.up a).elim 0 fun s => h.nodeClasses hn (Sum.inl s) := by
    rcases c.up a with _ | s
    · exact h.curvature_blockBundle hn _
    · rfl
  rw [this, neg_sub]
  rfl

theorem IsValid.range_chain_mem_block (r : Fin c.numNodes) (σ : c.PickIndex)
    (u : Fin c.nodeDim → ℂ) :
    Set.range (fun a : c.chain r => (h.nodeStep hn a).lineVec σ u) ⊆
      ((h.blockBundle hn (c.nodeBlock r)).space σ u : Set (X → ℂ)) := by
  rintro _ ⟨a, rfl⟩
  exact h.image_chain_subset_block hn σ u r ⟨_, a.2, rfl⟩

omit [Nonempty c.PickIndex] in
theorem range_chain_eq_image {Y : Type*} (r : Fin c.numNodes) (f : Fin c.numNodes → Y) :
    Set.range (fun a : c.chain r => f a) = f '' (c.chain r : Set _) :=
  Set.image_eq_range f (c.chain r : Set _) |>.symm

/-- The lines of the chain below and those of the chain of the node with its line off the node
below have the same span. -/
theorem IsValid.span_chain_low_eq {r s : Fin c.numNodes} (hs : c.low r = some s)
    (σ : c.PickIndex) (u : Fin c.nodeDim → ℂ) :
    Submodule.span ℂ (Set.range fun a : c.chain s => (h.nodeStep hn a).lineVec σ u) =
      Submodule.span ℂ (Set.range (Sum.elim (fun a : c.chain r => (h.nodeStep hn a).lineVec σ u)
        fun _ : Unit => (h.lowStep hn hs).lineVec σ u)) := by
  have hle : (h.nodeBundle hn s).space σ u ≤ (h.nodeBundle hn r).space σ u :=
    (h.lowStep hn hs).space_le σ u
  refine span_eq_span_of_orthogonal (S := (h.nodeBundle hn s).space σ u)
    (B := (h.blockBundle hn (c.nodeBlock r)).space σ u) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← h.low_block r s hs]
    exact h.range_chain_mem_block hn s σ u
  · rintro _ ⟨a | a, rfl⟩
    · exact h.range_chain_mem_block hn r σ u ⟨a, rfl⟩
    · exact h.space_le_block hn σ u r ((h.lowStep hn hs).lineVec_mem σ u)
  · rintro y hy _ ⟨a, rfl⟩
    exact h.hermitianPair_chainLine hn σ u a.2 hy
  · rintro y hy _ ⟨a | a, rfl⟩
    · exact h.hermitianPair_chainLine hn σ u a.2 (hle hy)
    · exact (h.lowStep hn hs).hermitianPair_lineVec σ u hy
  · have h1 := h.block_le_sup_chainLine hn σ u s
    rw [h.low_block r s hs, ← range_chain_eq_image] at h1
    exact h1
  · refine (h.block_le_sup_lowStep hn hs σ u).trans (sup_le (sup_le le_sup_left
      (le_sup_of_le_right (Submodule.span_mono ?_))) (le_sup_of_le_right (Submodule.span_mono ?_)))
    · rintro _ rfl
      exact ⟨Sum.inr (), rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩

/-- The lines of the chain of a last node and its last line span the block. -/
theorem IsValid.span_chain_end_eq {e : Fin c.numNodes}
    (hc : #(c.blockSet (c.nodeBlock e)) ≤ c.codim e + 1) (σ : c.PickIndex)
    (u : Fin c.nodeDim → ℂ) :
    Submodule.span ℂ (Set.range (Sum.elim (fun a : c.chain e => (h.nodeStep hn a).lineVec σ u)
        fun hk : PLift (c.kernelCard e = 1) => (h.endStep hn hk.down).lineVec σ u)) =
      Submodule.span ℂ (Set.range fun x : c.blockSet (c.nodeBlock e) =>
        (Pi.single (x : X) 1 : X → ℂ)) := by
  have hblock : (h.blockBundle hn (c.nodeBlock e)).space σ u = Submodule.span ℂ (Set.range
      fun x : c.blockSet (c.nodeBlock e) => (Pi.single (x : X) 1 : X → ℂ)) := by
    refine le_antisymm (echelonSpace_le fun a ha => Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩)
      (Submodule.span_le.2 ?_)
    rintro _ ⟨x, rfl⟩
    exact ((h.blockBundle hn _).isEchelon σ u).mem x.2
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rw [← hblock]
    rintro _ ⟨a | hk, rfl⟩
    · exact h.range_chain_mem_block hn e σ u ⟨a, rfl⟩
    · exact h.space_le_block hn σ u e ((h.endStep hn hk.down).lineVec_mem σ u)
  · rw [← hblock]
    refine (h.block_le_sup_chainLine hn σ u e).trans (sup_le ?_ (Submodule.span_mono ?_))
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show c.kernelCard e ≤ 1 by
        rw [kernelCard]; omega) with h0 | h1
      · refine echelonSpace_le fun a ha => ?_
        have hcard : #(c.kernel σ.1 e) = 0 := by
          rw [← Fintype.card_coe, ← Fintype.card_congr (h.kernelNumbering σ e),
            Fintype.card_fin]
          exact h0
        exact absurd (Finset.card_eq_zero.1 hcard ▸ ha) (Finset.notMem_empty a)
      · refine ((h.endStep hn h1).space_le_sup_line σ u).trans
          (sup_le ?_ (Submodule.span_mono ?_))
        · exact echelonSpace_le fun a ha => absurd ha (Finset.notMem_empty a)
        · rintro _ rfl
          exact ⟨Sum.inr ⟨h1⟩, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨Sum.inl ⟨a, ha⟩, rfl⟩

/-- **The relation of a node is exact** on the atlas of the flags, for full flags. -/
theorem IsValid.classMap_nodeRelation_mem_exactIdeal (hfull : c.HasFullFlags)
    (r : Fin c.numNodes) :
    classMap (h.nodeClasses hn) (h.nodeClasses_mem hn) (c.nodeRelation r) ∈
      (h.nodeAtlas hn).exactIdeal := by
  classical
  have hrank : c.nodeRank r =
      ((c.low r).map c.codim).getD #(c.blockSet (c.nodeBlock r)) -
        ((c.up r).map c.codim).getD 0 := rfl
  have hup := h.codim_up r
  obtain ⟨σ₀⟩ := ‹Nonempty c.PickIndex›
  rcases hl : c.low r with _ | s
  · obtain ⟨o, ho, hcard⟩ := hfull (c.nodeBlock r)
    obtain ⟨e, he, heb, hre, hec⟩ : ∃ e, c.low e = none ∧ c.nodeBlock e = c.nodeBlock r ∧
        c.codim r ≤ c.codim e ∧ #(c.blockSet (c.nodeBlock r)) ≤ c.codim e + 1 := by
      rcases o with _ | t
      · simp only [Option.map_none, Option.getD_none] at hcard
        exact ⟨r, hl, rfl, le_rfl, by omega⟩
      · obtain ⟨htb, htl⟩ := ho t rfl
        simp only [Option.map_some, Option.getD_some] at hcard
        rcases le_total (c.codim r) (c.codim t) with h1 | h1
        · exact ⟨t, htl, htb, h1, hcard⟩
        · exact ⟨r, hl, rfl, le_rfl, by omega⟩
    have hsub : c.chain r ⊆ c.chain e := chain_subset_of_mem e r
      (h.mem_chain_of_low_eq_none e he r hl heb.symm hre)
    have hke : c.kernelCard e ≤ 1 := by rw [kernelCard, heb]; omega
    have hce := h.card_kernel σ₀.1 e σ₀.2
    let y : Fin c.numNodes ⊕ PLift (c.kernelCard e = 1) → (h.nodeAtlas hn).classForms :=
      Sum.elim (fun a => (h.nodeStep hn a).line.curvatureClass)
        fun hk => (h.endStep hn hk.down).line.curvatureClass
    refine ChartAtlas.classMap_nodeRelation_mem_exactIdeal _ (h.classMap_nodeRoot hn) r
      (s := (c.chain e \ c.chain r).disjSum Finset.univ) y ?_ fun n hn0 => ?_
    · rw [Finset.card_disjSum, Finset.card_sdiff_of_subset hsub, h.card_chain, h.card_chain,
        hrank, hl, Option.map_none, Option.getD_none, Finset.card_univ]
      have hk1 : Fintype.card (PLift (c.kernelCard e = 1)) ≤ 1 :=
        Fintype.card_le_one_iff.2 fun a b => Subsingleton.elim a b
      rw [heb] at hce
      by_cases hk : c.kernelCard e = 1
      · rw [kernelCard, heb] at hk
        omega
      · have : IsEmpty (PLift (c.kernelCard e = 1)) := ⟨fun p => hk p.down⟩
        rw [Fintype.card_eq_zero]
        omega
    · have key := LineField.sum_curvatureClass_pow_sub_mem_exactIdeal
        (N := Sum.elim (fun a : c.chain e => (h.nodeStep hn a).line)
          fun hk : PLift (c.kernelCard e = 1) => (h.endStep hn hk.down).line)
        (M := fun x : c.blockSet (c.nodeBlock e) => LineField.const (h.nodeAtlas hn)
          (WithLp.toLp 2 (Pi.single (x : X) 1) : EuclideanSpace ℂ X) (fun h0 => by
            simpa using congrFun (congrArg WithLp.ofLp h0) (x : X)))
        (fun σ u => ?_) (fun σ u => ?_) (fun σ u => ?_) hn0
      · have hM : ∀ x : c.blockSet (c.nodeBlock e), LineField.curvatureClass
            (LineField.const (h.nodeAtlas hn)
              (WithLp.toLp 2 (Pi.single (x : X) 1) : EuclideanSpace ℂ X) (fun h0 => by
                simpa using congrFun (congrArg WithLp.ofLp h0) (x : X))) = 0 := fun x =>
          Subtype.ext (LineField.curvature_const _ _)
        have h2 := (h.nodeAtlas hn).exactIdeal.neg_mem key
        convert h2 using 1
        rw [Finset.sum_disjSum, hl, Fintype.sum_sum_type]
        simp only [optChain, Option.elim_none, Finset.sum_empty, Sum.elim_inl, Sum.elim_inr, y]
        have hzero : ∑ x : c.blockSet (c.nodeBlock e), (LineField.curvatureClass
            (LineField.const (h.nodeAtlas hn) (WithLp.toLp 2 (Pi.single (x : X) 1) :
              EuclideanSpace ℂ X) (fun h0 => by
                simpa using congrFun (congrArg WithLp.ofLp h0) (x : X)))) ^ n = 0 :=
          Finset.sum_eq_zero fun x _ => by rw [hM x, zero_pow hn0.ne']
        change _ = -(∑ a : c.chain e, (h.nodeStep hn a).line.curvatureClass ^ n +
          ∑ hk : PLift (c.kernelCard e = 1),
            (h.endStep hn hk.down).line.curvatureClass ^ n - _)
        erw [hzero]
        rw [Finset.sum_coe_sort (c.chain e) fun a => (h.nodeStep hn a).line.curvatureClass ^ n,
          ← Finset.sum_sdiff hsub]
        abel
      · rintro (a | hk) (b | hk') hab
        · exact h.inner_chainLine_eq_zero hn σ u e a a.2 b b.2 fun e => hab
            (congrArg Sum.inl (Subtype.ext e))
        · exact inner_eq_zero_symm.1 (EchelonBundle.Step.inner_line_eq_zero _ _ σ u
            (h.space_le_of_mem_chain hn σ u e a a.2))
        · exact EchelonBundle.Step.inner_line_eq_zero _ _ σ u
            (h.space_le_of_mem_chain hn σ u e b b.2)
        · exact absurd (congrArg Sum.inr (Subsingleton.elim hk hk')) hab
      · intro a b hab
        simpa [LineField.const, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Pi.single_apply] using hab
      · refine Eq.trans ?_ ((span_range_toLp_eq (h.span_chain_end_eq hn (heb.symm ▸ hec) σ u)))
        congr 2
        funext a
        rcases a with a | hk <;> rfl
  · have hs2 := h.codim_low r s hl
    refine ChartAtlas.classMap_nodeRelation_mem_exactIdeal _ (h.classMap_nodeRoot hn) r
      (s := (Finset.univ : Finset Unit))
      (fun _ => (h.lowStep hn hl).line.curvatureClass) ?_ fun n hn0 => ?_
    · rw [hrank, hl, Option.map_some, Option.getD_some, Finset.card_univ, Fintype.card_unit]
      omega
    · have key := LineField.sum_curvatureClass_pow_sub_mem_exactIdeal
        (N := fun a : c.chain s => (h.nodeStep hn a).line)
        (M := Sum.elim (fun a : c.chain r => (h.nodeStep hn a).line)
          fun _ : Unit => (h.lowStep hn hl).line)
        (fun σ u => ?_) (fun σ u => ?_) (fun σ u => ?_) hn0
      · convert key using 1
        rw [Fintype.sum_sum_type, hl, optChain, Option.elim_some]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [← Finset.sum_coe_sort (c.chain s), ← Finset.sum_coe_sort (c.chain r)]
      · exact fun a b hab => h.inner_chainLine_eq_zero hn σ u s a a.2 b b.2
          (Subtype.coe_injective.ne hab)
      · rintro (a | a) (b | b) hab
        · exact h.inner_chainLine_eq_zero hn σ u r a a.2 b b.2 fun e => hab
            (congrArg Sum.inl (Subtype.ext e))
        · exact inner_eq_zero_symm.1 (h.inner_lowStep_chainLine_eq_zero hn hl σ u a.2)
        · exact h.inner_lowStep_chainLine_eq_zero hn hl σ u b.2
        · exact absurd (congrArg Sum.inr (Subsingleton.elim a b)) hab
      · refine (span_range_toLp_eq (h.span_chain_low_eq hn hl σ u)).trans ?_
        congr 2
        funext a
        rcases a with a | a <;> rfl

end Configuration

end HodgeRiemann
