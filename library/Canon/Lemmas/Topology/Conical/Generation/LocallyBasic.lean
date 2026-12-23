/-
Stratified spaces which are locally basics.
-/
import Canon.Lemmas.Topology.Conical.Maps
import Canon.Lemmas.Topology.Conical.Examples

/-!
# Spaces which are locally basics

A compact space with a conically smooth structure meets finitely many strata.  A stratified space
which near each point is a basic with compact conically smooth link, with the same strata but
perhaps another order on their labels, is `C⁰` stratified.

## Main results

* `Topology.ConicallySmoothStructure.finite_range_strat`.
* `Topology.ConicallySmoothStructure.isCZeroStratified_of_basics`.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

/-- Continuous maps of posets with the upper topologies are monotone. -/
theorem monotone_of_continuous_withUpper {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    {f : WithUpper P → WithUpper Q} (hf : Continuous f) : Monotone f := fun _ q h =>
  IsUpper.isLowerSet_of_isClosed ((isClosed_Iic (a := f q)).preimage hf) h le_rfl

/-- A monotone map from a finite poset is continuous for the upper topologies. -/
theorem continuous_of_monotone_of_finite {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P]
    {f : WithUpper P → WithUpper Q} (hf : Monotone f) : Continuous f := by
  refine IsUpper.continuous_iff_Iic.2 fun w => ?_
  have : f ⁻¹' Iic w = ⋃ p ∈ f ⁻¹' Iic w, Iic p := Subset.antisymm
    (fun p hp => mem_biUnion hp (le_refl p))
    (iUnion₂_subset fun p hp q (hq : q ≤ p) => (hf hq).trans (show f p ≤ w from hp))
  rw [this]
  have : Finite (WithUpper P) := Finite.of_equiv P WithUpper.toUpper
  exact (toFinite _).isClosed_biUnion fun p _ => isClosed_Iic

/-- The stratum of a point of a basic is that of the cone coordinate. -/
theorem StratifiedSpace.openConeStrat_mk (L : StratifiedSpace.{0}) {t : ℝ≥0} (ht : t ≠ 0)
    (z : L.carrier) : L.openConeStrat (OpenCone.mk t z) =
      WithUpper.toUpper ((WithUpper.ofUpper (L.strat z) : L.poset) : WithBot L.poset) :=
  if_neg ht

theorem StratifiedSpace.openConeStrat_apex (L : StratifiedSpace.{0}) :
    L.openConeStrat OpenCone.apex = WithUpper.toUpper ⊥ :=
  rfl

namespace ConicallySmoothStructure

variable {L : StratifiedSpace.{0}}

/-- A compact space with a conically smooth structure meets finitely many strata. -/
theorem finite_range_strat (a : ConicallySmoothStructure L) [CompactSpace L.carrier] :
    (range L.strat).Finite := by
  induction hm : a.1 using WellFoundedLT.induction generalizing L a with
  | _ m ih =>
  choose φ hφ hmem using fun x => a.exists_mem_range_map x
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => range (φ x).map)
    (fun x => (a.isOpenEmbedding_map (hφ x)).isOpen_range)
    fun x _ => mem_iUnion.2 ⟨x, hmem x⟩
  refine (s.finite_toSet.biUnion fun x _ => ?_ :
    (⋃ x ∈ (s : Set L.carrier), L.strat '' range (φ x).map).Finite).subset ?_
  · obtain ⟨-, F, hF, -⟩ := a.isStratifiedOpenEmbedding_map (hφ x)
    have := a.compactSpace_link (hφ x)
    refine (((ih _ (hm ▸ a.rank_lt_of_mem (hφ x)) (φ x).str rfl).image fun q => WithUpper.toUpper
      ((WithUpper.ofUpper q : (φ x).link.poset) : WithBot (φ x).link.poset)).insert
        (WithUpper.toUpper ⊥) |>.image F.base).subset ?_
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨(φ x).link.openConeStrat z.2, ?_, ?_⟩
    · rcases OpenCone.eq_apex_or_eq_mk z.2 with h | ⟨t, y, ht, h⟩ <;> rw [h]
      · exact .inl rfl
      · exact .inr ⟨_, mem_range_self y, ((φ x).link.openConeStrat_mk ht.ne' y).symm⟩
    · rw [← hF]
      exact (F.comm z).symm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hs (mem_univ y))
    exact mem_biUnion hx (mem_image_of_mem _ hy)

/-- The product of a σ-compact weakly locally compact space with a cone on a compact space is
paracompact. -/
theorem paracompactSpace_prod_openCone [CompactSpace L.carrier] (A : Type) [TopologicalSpace A]
    [T2Space A] [WeaklyLocallyCompactSpace A] [SigmaCompactSpace A] :
    ParacompactSpace (A × OpenCone L.carrier) := by
  have : WeaklyLocallyCompactSpace (OpenCone L.carrier) := ⟨fun c =>
    ⟨{c' | OpenCone.radius c' ≤ OpenCone.radius c + 1}, OpenCone.isCompact_radius_le _,
      mem_of_superset ((isOpen_lt OpenCone.continuous_radius continuous_const).mem_nhds
        (lt_add_one (OpenCone.radius c))) fun c' hc' => (show OpenCone.radius c' < _ from hc').le⟩⟩
  have : SigmaCompactSpace (OpenCone L.carrier) :=
    ⟨⟨fun k : ℕ => {c | OpenCone.radius c ≤ (k : ℝ≥0)}, fun k => OpenCone.isCompact_radius_le _,
      eq_univ_of_forall fun c => mem_iUnion.2 (exists_nat_ge (OpenCone.radius c))⟩⟩
  infer_instance

/-- A stratified space is `C⁰` stratified if around every point it is, as a space, a basic with
compact conically smooth link in which it separates the same strata. -/
theorem isCZeroStratified_of_basics : ∀ {M : StratifiedSpace.{0}}
    (φ : M.carrier → BasicChart ConicallySmoothStructure M),
    (∀ x, CompactSpace (φ x).link.carrier) → (∀ x, IsOpenEmbedding (φ x).map) →
    (∀ x, x ∈ range (φ x).map) →
    (∀ x z z', M.strat ((φ x).map z) = M.strat ((φ x).map z') ↔
      (φ x).link.openConeStrat z.2 = (φ x).link.openConeStrat z'.2) →
    IsCZeroStratified M := by
  classical
  -- it is enough to treat `M` when the spaces with charts of smaller rank are treated
  suffices step : ∀ {M : StratifiedSpace.{0}}
      (φ : M.carrier → BasicChart ConicallySmoothStructure M),
      (∀ x {M' : StratifiedSpace.{0}} (φ' : M'.carrier → BasicChart ConicallySmoothStructure M'),
        (∀ y, (φ' y).str.1 < (φ x).str.1) →
        (∀ y, CompactSpace (φ' y).link.carrier) → (∀ y, IsOpenEmbedding (φ' y).map) →
        (∀ y, y ∈ range (φ' y).map) →
        (∀ y z z', M'.strat ((φ' y).map z) = M'.strat ((φ' y).map z') ↔
          (φ' y).link.openConeStrat z.2 = (φ' y).link.openConeStrat z'.2) →
        IsCZeroStratified M') →
      (∀ x, CompactSpace (φ x).link.carrier) → (∀ x, IsOpenEmbedding (φ x).map) →
      (∀ x, x ∈ range (φ x).map) →
      (∀ x z z', M.strat ((φ x).map z) = M.strat ((φ x).map z') ↔
        (φ x).link.openConeStrat z.2 = (φ x).link.openConeStrat z'.2) →
      IsCZeroStratified M by
    have key : ∀ (r : ℕ∞) {M : StratifiedSpace.{0}}
        (φ : M.carrier → BasicChart ConicallySmoothStructure M),
        (∀ x, (φ x).str.1 < r) →
        (∀ x, CompactSpace (φ x).link.carrier) → (∀ x, IsOpenEmbedding (φ x).map) →
        (∀ x, x ∈ range (φ x).map) →
        (∀ x z z', M.strat ((φ x).map z) = M.strat ((φ x).map z') ↔
          (φ x).link.openConeStrat z.2 = (φ x).link.openConeStrat z'.2) →
        IsCZeroStratified M := by
      intro r
      induction r using WellFoundedLT.induction with
      | _ r ih => exact fun φ hr => step φ fun x _ φ' h' => ih _ (hr x) φ' h'
    exact @fun M φ => step φ fun x _ φ' h' => key _ φ' h'
  intro M φ ih hco hemb hmem hval
  -- the values on the link of the chart at `x`
  have hone : ∀ x, Continuous fun z : (φ x).link.carrier => (φ x).map (0, OpenCone.mk 1 z) :=
    fun x => (hemb x).continuous.comp (continuous_const.prodMk (OpenCone.continuous_mk.comp
      (continuous_const.prodMk continuous_id)))
  let g : ∀ x, C((φ x).link.carrier, WithUpper M.poset) := fun x =>
    ⟨fun z => M.strat ((φ x).map (0, OpenCone.mk 1 z)), M.strat.continuous.comp (hone x)⟩
  have hcoe : ∀ x (z z' : (φ x).link.carrier),
      (φ x).link.openConeStrat (OpenCone.mk 1 z) = (φ x).link.openConeStrat (OpenCone.mk 1 z') ↔
        (φ x).link.strat z = (φ x).link.strat z' := fun x z z' => by
    rw [StratifiedSpace.openConeStrat_mk _ one_ne_zero,
      StratifiedSpace.openConeStrat_mk _ one_ne_zero]
    exact ⟨fun h => WithUpper.ofUpper.injective
      (WithBot.coe_injective (congrArg WithUpper.ofUpper h)), fun h => by rw [h]⟩
  have hg : ∀ x z z', g x z = g x z' ↔ (φ x).link.strat z = (φ x).link.strat z' := fun x z z' =>
    (hval x _ _).trans (hcoe x z z')
  have hfin : ∀ x, (range (g x)).Finite := fun x => by
    have := hco x
    rcases isEmpty_or_nonempty (φ x).link.carrier with he | he
    · simp [range_eq_empty]
    refine ((φ x).str.finite_range_strat.image fun q => if h : ∃ z, (φ x).link.strat z = q then
      g x h.choose else g x (Classical.arbitrary _)).subset ?_
    rintro _ ⟨z, rfl⟩
    refine ⟨_, mem_range_self z, ?_⟩
    simp only [dif_pos (⟨z, rfl⟩ : ∃ z', (φ x).link.strat z' = (φ x).link.strat z)]
    exact (hg x _ z).2
      (⟨z, rfl⟩ : ∃ z', (φ x).link.strat z' = (φ x).link.strat z).choose_spec
  let P : ∀ x, Set M.poset := fun x => WithUpper.ofUpper '' range (g x)
  have hP : ∀ x, Finite (P x) := fun x => ((hfin x).image _).to_subtype
  have hPu : ∀ x, Finite (WithUpper (P x)) := fun x => Finite.of_equiv _ WithUpper.toUpper
  let g' : ∀ x, C((φ x).link.carrier, WithUpper (P x)) := fun x =>
    ⟨fun z => WithUpper.toUpper ⟨WithUpper.ofUpper (g x z), mem_image_of_mem _ (mem_range_self z)⟩,
      IsUpper.continuous_iff_Iic.2 fun w => (isClosed_Iic
        (a := WithUpper.toUpper (WithUpper.ofUpper w : P x).1)).preimage (g x).continuous⟩
  let Z : ∀ x, StratifiedSpace.{0} := fun x => ⟨(φ x).link.carrier, P x, g' x,
    WithUpperSet.continuous_toUpperSet_iff.2 fun z =>
      (hone x).continuousAt.eventually (M.eventually_strat_le _)⟩
  have hZ : ∀ x, IsCZeroStratified (Z x) := fun x => by
    choose η hη hmη using fun z => (φ x).str.exists_mem_range_map z
    refine ih x (M' := Z x) (fun z => ⟨(η z).dim, (η z).link, (η z).str, (η z).map⟩)
      (fun z => (φ x).str.rank_lt_of_mem (hη z))
      (fun z => (φ x).str.compactSpace_link (hη z))
      (fun z => (φ x).str.isOpenEmbedding_map (hη z)) hmη fun z w w' => ?_
    obtain ⟨-, F, hF, hFi⟩ := (φ x).str.isStratifiedOpenEmbedding_map (hη z)
    have hw : ∀ w, (φ x).link.strat ((η z).map w) = F.base ((η z).link.openConeStrat w.2) :=
      fun w => by rw [← hF]; exact F.comm w
    show g' x ((η z).map w) = g' x ((η z).map w') ↔
      (η z).link.openConeStrat w.2 = (η z).link.openConeStrat w'.2
    have hgg : g' x ((η z).map w) = g' x ((η z).map w') ↔
        g x ((η z).map w) = g x ((η z).map w') :=
      ⟨fun h => congrArg (fun q : WithUpper (P x) => WithUpper.toUpper (WithUpper.ofUpper q).1) h,
        fun h => congrArg WithUpper.toUpper (Subtype.ext (congrArg WithUpper.ofUpper h))⟩
    rw [hgg, hg x, hw, hw]
    exact ⟨fun h => hFi ⟨w, rfl⟩ ⟨w', rfl⟩ h, fun h => by rw [h]⟩
  have hpc : ∀ x, CompactSpace (Z x).carrier := hco
  have hpp : ∀ x, CompactSpace (WithUpper (Z x).poset) := fun x => Finite.compactSpace
  have hbasic : ∀ x, ParacompactSpace
      ((StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin (φ x).dim))).carrier ×
        (Z x).openCone.carrier) := fun x => by
    have := hco x
    exact paracompactSpace_prod_openCone (L := (φ x).link) (EuclideanSpace ℝ (Fin (φ x).dim))
  -- the order embedding of the strata of the basic
  let low : ∀ x, M.poset := fun x => WithUpper.ofUpper (M.strat ((φ x).map (0, OpenCone.apex)))
  have hlow : ∀ x (q : P x), low x ≤ q.1 ∧ low x ≠ q.1 := by
    rintro x ⟨_, _, ⟨z, rfl⟩, rfl⟩
    have := hco x
    constructor
    · have hcl : IsClosed {y : M.carrier | M.strat y ≤ g x z} :=
        isClosed_Iic.preimage M.strat.continuous
      have hlim : Tendsto (fun t : ℝ≥0 => (φ x).map (0, OpenCone.mk t z)) (𝓝[>] 0)
          (𝓝 ((φ x).map (0, OpenCone.apex))) := by
        refine (((hemb x).continuous.comp (continuous_const.prodMk
          (OpenCone.continuous_mk.comp (continuous_id.prodMk continuous_const)))).tendsto' 0 _
            (by simp)).mono_left inf_le_left
      refine hcl.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
      refine le_of_eq ((hval x _ _).2 ?_)
      rw [StratifiedSpace.openConeStrat_mk _ ht.ne', StratifiedSpace.openConeStrat_mk _ one_ne_zero]
    · intro h
      have h' := (hval x _ _).1 (WithUpper.ofUpper.injective h)
      rw [StratifiedSpace.openConeStrat_apex, StratifiedSpace.openConeStrat_mk _ one_ne_zero] at h'
      exact WithBot.bot_ne_coe (congrArg WithUpper.ofUpper h')
  let em : ∀ x, PUnit × WithBot (P x) → M.poset := fun x p =>
    WithBot.recBotCoe (low x) Subtype.val p.2
  have hem : ∀ x (p p' : PUnit × WithBot (P x)), em x p ≤ em x p' ↔ p ≤ p' := by
    rintro x ⟨⟨⟩, p⟩ ⟨⟨⟩, p'⟩
    rw [Prod.mk_le_mk, and_iff_right le_rfl]
    induction p using WithBot.recBotCoe with
    | bot =>
      induction p' using WithBot.recBotCoe with
      | bot => simp [em]
      | coe q => simpa [em] using (hlow x q).1
    | coe q =>
      induction p' using WithBot.recBotCoe with
      | bot => simpa [em] using fun h => (hlow x q).2 (le_antisymm (hlow x q).1 h)
      | coe q' => simp [em]
  let U : M.carrier → StratifiedSpace.{0} := fun x =>
    @StratifiedSpace.prod (StratifiedSpace.oneStratum (EuclideanSpace ℝ (Fin (φ x).dim)))
      (Z x).openCone (hbasic x)
  refine .of_openCover (X := M) U (fun x => ?_)
    (fun x => OrderEmbedding.ofMapLEIff (em x) (hem x)) (fun x => ?_) (fun x => ?_) (fun x p => ?_)
    fun y => ?_
  · have : Finite (WithBot (P x)) := inferInstanceAs (Finite (Option (P x)))
    have : Finite (PUnit.{1} × WithBot (P x)) := inferInstance
    refine ⟨⟨(φ x).map, (hemb x).continuous⟩,
      ⟨fun p => WithUpper.toUpper (em x (WithUpper.ofUpper p)),
        @continuous_of_monotone_of_finite (PUnit.{1} × WithBot (P x)) M.poset _ _ _ _
          fun p p' h => (hem x _ _).2 h⟩, fun z => ?_⟩
    obtain ⟨p, c⟩ := z
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, ht, rfl⟩
    · exact (hval x (p, _) (0, OpenCone.apex)).2 rfl
    · show M.strat ((φ x).map (p, OpenCone.mk t y)) =
        WithUpper.toUpper (em x (PUnit.unit,
          WithUpper.ofUpper ((Z x).openConeStrat (OpenCone.mk t y))))
      rw [StratifiedSpace.openConeStrat_mk _ ht.ne']
      refine (hval x (p, _) (0, OpenCone.mk 1 y)).2 ?_
      rw [StratifiedSpace.openConeStrat_mk _ ht.ne',
        StratifiedSpace.openConeStrat_mk _ one_ne_zero]
  · have := hbasic x
    exact .prod (isCZeroStratified_oneStratum_euclidean _) (.openCone (hZ x))
  · exact hemb x
  · rfl
  · exact ⟨y, hmem y⟩

end ConicallySmoothStructure

end Topology
