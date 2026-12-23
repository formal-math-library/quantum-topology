/-
Irreducibility of exteriors in the 3-sphere with a finitely generated degree kernel.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.VanKampenFree
import Canon.Lemmas.GroupTheory.KernelNotFG
import Canon.Lemmas.Manifold3.IrreducibleComplement
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Manifold3.Irreducible

/-!
# Finitely generated degree kernels and irreducibility

Let `E` be a path-connected subset of the 3-sphere whose complement is covered by connected sets
`C i` that miss the interior of `E`, for instance the exterior of a tube of a link, and let `φ` be
a homomorphism of its group onto the integers that is nontrivial on some loop in every `C i`.  A
bicollared sphere of `E` with some `C i` on either side would split the group as a free product
with `φ` nontrivial on both factors, and then the kernel of `φ` is not finitely generated.  So a
finitely generated kernel makes `E` irreducible (`Manifold3.isIrreducible_of_fg_ker`).
-/

open Set Metric Topology

namespace Manifold3

/-- In a path-connected space covered by two open sets with path-connected intersection both sets
are path-connected. -/
theorem isPathConnected_of_union {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hUVc : IsPathConnected (U ∩ V)) : IsPathConnected U := by
  obtain ⟨x₀, hx₀, hjoin⟩ := hUVc
  refine ⟨x₀, hx₀.1, fun {u} hu => JoinedIn.symm ?_⟩
  by_cases huV : u ∈ V
  · exact ((hjoin ⟨hu, huV⟩).mono inter_subset_left).symm
  let γ := PathConnectedSpace.somePath u x₀
  -- the first time the path meets `V`
  set S : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ γ.extend t ∈ V} with hS
  have h1 : (1 : ℝ) ∈ S := ⟨right_mem_Icc.2 zero_le_one, by rw [γ.extend_one]; exact hx₀.2⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set s := sInf S with hs
  have hs0 : 0 ≤ s := le_csInf ⟨1, h1⟩ fun t ht => ht.1.1
  have hs1 : s ≤ 1 := csInf_le hbdd h1
  have hbelow : ∀ t, 0 ≤ t → t < s → γ.extend t ∉ V := fun t ht hts hh =>
    not_lt.2 (csInf_le hbdd ⟨⟨ht, hts.le.trans hs1⟩, hh⟩) hts
  have hsU : γ.extend s ∈ U := by
    rcases (hUV.ge (mem_univ (γ.extend s)) : γ.extend s ∈ U ∪ V) with h | h
    · exact h
    rcases eq_or_lt_of_le hs0 with h0 | h0
    · rw [← h0, γ.extend_zero] at h
      exact absurd h huV
    · obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hV.preimage γ.continuous_extend) s h
      obtain ⟨t, hts, ht⟩ := exists_between (max_lt h0 (sub_lt_self s hε))
      have h2 := max_lt_iff.1 hts
      exact absurd (hεV (mem_ball.2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)))
        (hbelow t h2.1.le ht)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (hU.preimage γ.continuous_extend) s hsU
  obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt ⟨1, h1⟩ (lt_add_of_pos_right s hε)
  have hst : s ≤ t := csInf_le hbdd ht
  have htU : ∀ r ∈ Icc 0 t, γ.extend r ∈ U := fun r hr => by
    by_cases hrs : r < s
    · exact (hUV.ge (mem_univ (γ.extend r))).resolve_right (hbelow r hr.1 hrs)
    · exact hεU (mem_ball.2 (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hr.2, not_lt.1 hrs]))
  have hj : JoinedIn U u (γ.extend t) := by
    refine JoinedIn.ofLine (f := fun r => γ.extend (r * t)) ?_ ?_ ?_ ?_
    · exact (γ.continuous_extend.comp (continuous_id.mul continuous_const)).continuousOn
    · simp
    · simp
    · rintro _ ⟨r, hr, rfl⟩
      exact htU _ ⟨mul_nonneg hr.1 (hst.trans' hs0), mul_le_of_le_one_left (hst.trans' hs0) hr.2⟩
  exact hj.trans ((hjoin ⟨htU t ⟨hst.trans' hs0, le_rfl⟩, ht.2⟩).mono inter_subset_left).symm

/-- **A finitely generated degree kernel makes an exterior irreducible.** -/
theorem isIrreducible_of_fg_ker {ι : Type*}
    {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} [PathConnectedSpace E]
    {C : ι → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : ∀ i, IsPreconnected (C i))
    (hcover : Eᶜ ⊆ ⋃ i, C i) (hint : ∀ i, Disjoint (C i) (interior E))
    {x : E} (φ : FundamentalGroup E x →* Multiplicative ℤ) (hfg : φ.ker.FG)
    (hnt : ∀ i, ∃ (y : ↥((Subtype.val : E → _) ⁻¹' C i))
      (a : FundamentalGroup ↥((Subtype.val : E → _) ⁻¹' C i) y), ∀ δ : Path (y : E) x,
        φ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y a)) ≠ 1) :
    IsIrreducible E := by
  intro c hc
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hemb : IsOpenEmbedding fun q => (c q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isOpenEmbedding_of_continuous_of_injective (F := EuclideanSpace ℝ (Fin 3)) rfl
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩)
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective)
  set cc := fun q => (c q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) with hcc
  have hccE : range cc ⊆ interior E :=
    interior_maximal (by rintro _ ⟨q, rfl⟩; exact (c q).2) hemb.isOpen_range
  have hCS : ∀ i, Disjoint (C i) (range fun s => cc (s, 0)) := fun i =>
    (hint i).mono_right ((range_comp_subset_range (fun s => (s, (0 : ℝ))) cc).trans hccE)
  obtain ⟨f, hf, ho, hS⟩ := exists_ball_of_bicollar_sphere hemb
  set B := f '' {v | ‖(v : EuclideanSpace ℝ (Fin 3))‖ < 1} with hB
  have hside : ∀ i, C i ⊆ B ∨ Disjoint (C i) (range f) := fun i =>
    subset_image_or_disjoint_range hf ho (hC i) (hS ▸ hCS i)
  -- a ball that misses every `C i` lies in `E`
  have hball : ∀ g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsEmbedding g →
      IsOpen (g '' {v | ‖(v : EuclideanSpace ℝ (Fin 3))‖ < 1}) →
      g '' {v | ‖(v : EuclideanSpace ℝ (Fin 3))‖ = 1} = (range fun s => cc (s, 0)) →
      (∀ i, Disjoint (C i) (range g)) → BoundsBall (range fun s => c (s, 0)) := by
    intro g hg hgo hgS hgC
    refine exists_ball_subtype_of_range_subset hg hgo ?_ fun z hz => by_contra fun hzE => ?_
    · rw [hgS, ← range_comp]
      rfl
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hzE)
      exact disjoint_left.1 (hgC i) hi hz
  by_cases hout : ∀ i, Disjoint (C i) (range f)
  · exact hball f hf ho hS hout
  by_cases hin : ∀ i, C i ⊆ B
  · have hBp : IsPreconnected B :=
      (RoundSphere.isPreconnected_setOf_norm_lt_one _).image f hf.continuous.continuousOn
    have hBS : Disjoint B (range fun s => cc (s, 0)) := by
      rw [← hS, hB, disjoint_image_iff hf.injective]
      exact disjoint_left.2 fun v hv hv' => (ne_of_lt hv) hv'
    obtain ⟨g, hg, hgo, hgS, hgB⟩ := exists_ball_disjoint_of_isPreconnected hemb hBp hBS
    exact hball g hg hgo hgS fun i => hgB.mono_left (hin i)
  exfalso
  push Not at hout hin
  obtain ⟨i, hi⟩ := hout
  obtain ⟨j, hj⟩ := hin
  have hiB : C i ⊆ B := (hside i).resolve_right hi
  have hjB : Disjoint (C j) (range f) := (hside j).resolve_left hj
  -- the two sides, thickened by the collar
  have hclosed : IsClosed (range f) := by
    have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    exact (isCompact_range hf.continuous).isClosed
  set U : Set E := Subtype.val ⁻¹' (B ∪ range cc) with hU
  set V : Set E := Subtype.val ⁻¹' ((range f)ᶜ ∪ range cc) with hV
  have hUo : IsOpen U := (ho.union hemb.isOpen_range).preimage continuous_subtype_val
  have hVo : IsOpen V :=
    (hclosed.isOpen_compl.union hemb.isOpen_range).preimage continuous_subtype_val
  have hinter : U ∩ V = range c := by
    ext z
    refine ⟨fun hz => ?_, ?_⟩
    · rcases hz with ⟨hz1 | hz1, hz2 | hz2⟩
      · exact absurd (image_subset_range f _ hz1) hz2
      all_goals first
        | exact Exists.imp (fun q hq => Subtype.ext hq) hz1
        | exact Exists.imp (fun q hq => Subtype.ext hq) hz2
    · rintro ⟨q, rfl⟩
      exact ⟨Or.inr ⟨q, rfl⟩, Or.inr ⟨q, rfl⟩⟩
  have hUV : U ∪ V = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range f
    · obtain ⟨v, hv⟩ := hz
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 v.2) with h | h
      · exact Or.inl (Or.inl ⟨v, h, hv⟩)
      · obtain ⟨s, hs⟩ := hS.le ⟨v, h, hv⟩
        exact Or.inl (Or.inr ⟨(s, 0), hs⟩)
    · exact Or.inr (Or.inl hz)
  have hsc : IsSimplyConnected (U ∩ V) := by
    rw [hinter, ← image_univ, hc.isEmbedding.isSimplyConnected_image]
    have := simplyConnectedSpace_sphere_prod_real
    exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace_iff.2 this
  have hUc : IsPathConnected U := isPathConnected_of_union hUo hVo hUV hsc.isPathConnected
  have hVc : IsPathConnected V :=
    isPathConnected_of_union hVo hUo (union_comm U V ▸ hUV) (inter_comm U V ▸ hsc.isPathConnected)
  obtain ⟨x₀, hx₀⟩ := hsc.nonempty
  have := hsc.simplyConnectedSpace
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  have := isPathConnected_iff_pathConnectedSpace.1 hVc
  let p : Path x₀ x := PathConnectedSpace.somePath x₀ x
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  have hfg' : (φ.comp e.toMonoidHom).ker.FG := φ.fg_ker_comp_mulEquiv e hfg
  -- an element of each factor on which `φ` is nontrivial
  have key : ∀ (W : Set E) (hW : x₀ ∈ W), PathConnectedSpace W → ∀ k,
      (Subtype.val : E → _) ⁻¹' C k ⊆ W → ∃ b : FundamentalGroup W ⟨x₀, hW⟩,
        φ.comp e.toMonoidHom
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hW⟩ b) ≠ 1 := by
    intro W hW _ k hk
    obtain ⟨y, a, ha⟩ := hnt k
    let δ : Path (⟨y, hk y.2⟩ : W) ⟨x₀, hW⟩ := PathConnectedSpace.somePath _ _
    refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map (ContinuousMap.inclusion hk) y a), ?_⟩
    have h1 := ha ((δ.map continuous_subtype_val).trans p)
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans] at h1
    have h2 := FundamentalGroup.map_fundamentalGroupMulEquivOfPath
      (⟨Subtype.val, continuous_subtype_val⟩ : C(W, E)) δ
      (FundamentalGroup.map (ContinuousMap.inclusion hk) y a)
    refine fun h3 => h1 (Eq.trans (congrArg φ (congrArg e ?_)) h3)
    exact (congrArg _ (FundamentalGroup.map_comp_apply _ _ y a)).trans h2.symm
  obtain ⟨b₁, hb₁⟩ := key U hx₀.1 inferInstance i fun z hz => Or.inl (hiB hz)
  obtain ⟨b₂, hb₂⟩ := key V hx₀.2 inferInstance j fun z hz => Or.inl (disjoint_left.1 hjB hz)
  refine MonoidHom.not_fg_ker_of_coprod _ _ (fun f g =>
    FundamentalGroup.existsUnique_monoidHom_of_isOpen_union_of_subsingleton hUo hVo hUV hUc hVc
      hsc.isPathConnected hx₀.1 hx₀.2 inferInstance f g) (φ.comp e.toMonoidHom) hb₁ hb₂ hfg'

end Manifold3
