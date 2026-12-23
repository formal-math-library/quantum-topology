/-
Charts whose links meet every element of their posets.
-/
import Canon.Lemmas.Topology.Conical.Generation.LocallyBasic
import Canon.Lemmas.Topology.Conical.Atlas

/-!
# Charts whose links meet all their strata

The poset of a link may have elements over no point.  A compact link meets finitely many strata,
and over these alone it is again a conically smooth stratified space with the charts whose links
meet all their strata; the identity is conically smooth between the two.  So every chart has a
chart with the same image whose link meets all its strata.

## Main results

* `Topology.smoothOn_id_of_common_charts`.
* `Topology.ConicallySmoothStructure.exists_metStrata_structure`.
* `Topology.ConicallySmoothStructure.exists_chart_surjective`.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

namespace StratifiedSpace

variable (L : StratifiedSpace.{0})

/-- The strata that meet the space. -/
def metSet : Set L.poset :=
  WithUpper.ofUpper '' range L.strat

/-- A stratified space over the strata that meet it. -/
abbrev metStrata : StratifiedSpace.{0} where
  carrier := L.carrier
  poset := L.metSet
  strat := ⟨fun z => WithUpper.toUpper ⟨WithUpper.ofUpper (L.strat z),
      mem_image_of_mem _ (mem_range_self z)⟩,
    IsUpper.continuous_iff_Iic.2 fun w => (isClosed_Iic
      (a := WithUpper.toUpper (WithUpper.ofUpper w : L.metSet).1)).preimage L.strat.continuous⟩
  continuous_toUpperSet := WithUpperSet.continuous_toUpperSet_iff.2 L.eventually_strat_le

theorem surjective_metStrata : Function.Surjective L.metStrata.strat := by
  intro w
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (WithUpper.ofUpper w : L.metSet).2
  exact ⟨z, WithUpper.ofUpper.injective (Subtype.ext hz)⟩

/-- The cone on a space that meets all its strata meets all its own. -/
theorem surjective_openConeStrat (h : Function.Surjective L.strat) :
    Function.Surjective L.openConeStrat := by
  intro w
  obtain ⟨w, rfl⟩ : ∃ v, WithUpper.toUpper v = w := ⟨WithUpper.ofUpper w, rfl⟩
  induction w using WithBot.recBotCoe with
  | bot => exact ⟨OpenCone.apex, rfl⟩
  | coe q =>
    obtain ⟨z, hz⟩ := h (WithUpper.toUpper q)
    exact ⟨OpenCone.mk 1 z, by rw [openConeStrat_mk _ one_ne_zero, hz]; rfl⟩

end StratifiedSpace

open ConicalLevel in
/-- If each point of a space with two conically smooth structures has small charts of both, the
identity between the basics on it is conically smooth. -/
theorem smoothOn_id_of_common_charts {L L' : StratifiedSpace.{0}}
    (a : ConicallySmoothStructure L) (b : ConicallySmoothStructure L')
    (e : L.carrier ≃ₜ L'.carrier) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ x : L.carrier, ∀ N, IsOpen N → x ∈ N → ∃ β ∈ a.charts, x ∈ range β.map ∧
      range β.map ⊆ N ∧ (⟨β.dim, β.link, β.str, e ∘ β.map⟩ :
        BasicChart ConicallySmoothStructure L') ∈ b.charts)
    (U : Set (E × OpenCone L.carrier)) (g : E × OpenCone L.carrier → E × OpenCone L'.carrier)
    (hg₀ : ∀ p, g (p, OpenCone.apex) = (p, OpenCone.apex))
    (hg : ∀ p t z, g (p, OpenCone.mk t z) = (p, OpenCone.mk t (e z)))
    (hc : Continuous g) (hk : ∀ k, ConicallyContDiffAlong k E E univ g) :
    conicallySmoothLevel.SmoothOn a b E E U g := by
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨hc.continuousOn, fun p _ _ => ⟨univ, isOpen_univ, mem_univ _,
    fun k => (hk k).mono (subset_univ _)⟩, fun ψ hψ => ?_, fun χ hχ k hk' => ?_⟩
  · refine ConicalLevel.SmoothOn.of_local fun y _ => ?_
    obtain ⟨β, hβ, hyβ, hβψ, hβ'⟩ := h (ψ.map (y.1.2.2, y.2)) (range ψ.map)
      (a.isOpenEmbedding_map hψ).isOpen_range (mem_range_self _)
    let β' : BasicChart ConicallySmoothStructure L' := ⟨β.dim, β.link, β.str, e ∘ β.map⟩
    let W := ψ.coneChart E ⁻¹' range (β.coneChart E)
    have hcoe : ∀ z, g (β.coneChart E z) = β'.coneChart E z := fun z => hg _ _ _
    refine ⟨W, (isOpenEmbedding_coneChart β (a.isOpenEmbedding_map hβ) E).isOpen_range.preimage
      (isOpenEmbedding_coneChart ψ (a.isOpenEmbedding_map hψ) E).continuous, ?_, ?_⟩
    · show (y.1.1, OpenCone.mk _ (ψ.map (y.1.2.2, y.2))) ∈ range (β.coneChart E)
      exact (mem_range_coneChart β (Real.toNNReal_pos.2 (Real.exp_pos _))).2 hyβ
    · refine ((smoothOn_coneChart b hβ' E univ).comp (smoothOn_coneCoordinates a hψ hβ E
        (coneCoordinates β (ψ.coneChart E)) (ψ.coneChart E ⁻¹' U ∩ W) fun z hz =>
          eqOn_coneCoordinates β _ hz.2) (mapsTo_univ _ _)).congr fun z hz => ?_
      show g (ψ.coneChart E z) = β'.coneChart E (coneCoordinates β (ψ.coneChart E) z)
      refine Eq.trans ?_ (hcoe _)
      exact congrArg g (eqOn_coneCoordinates β (ψ.coneChart E) hz.2).symm
  · have hemb := isOpenEmbedding_coneChart χ (b.isOpenEmbedding_map hχ) E
    refine ConicalLevel.SmoothOn.of_source
      (hemb.toIsEmbedding.continuousOn_iff.2 (hc.continuousOn.congr hk'))
      (fun p hp => χ.apex_notMem_range_coneChart p (hg₀ p ▸ hp.2 : (p, OpenCone.apex) ∈ _))
      fun ψ hψ => ?_
    refine ConicalLevel.SmoothOn.of_local fun y _ => ?_
    obtain ⟨β, hβ, hyβ, hβψ, hβ'⟩ := h (ψ.map (y.1.2.2, y.2)) (range ψ.map)
      (a.isOpenEmbedding_map hψ).isOpen_range (mem_range_self _)
    let β' : BasicChart ConicallySmoothStructure L' := ⟨β.dim, β.link, β.str, e ∘ β.map⟩
    let W := ψ.coneChart E ⁻¹' range (β.coneChart E)
    let V := β'.coneChart E ⁻¹' range (χ.coneChart E)
    have hcoe : ∀ z, g (β.coneChart E z) = β'.coneChart E z := fun z => hg _ _ _
    refine ⟨W, (isOpenEmbedding_coneChart β (a.isOpenEmbedding_map hβ) E).isOpen_range.preimage
      (isOpenEmbedding_coneChart ψ (a.isOpenEmbedding_map hψ) E).continuous, ?_, ?_⟩
    · show (y.1.1, OpenCone.mk _ (ψ.map (y.1.2.2, y.2))) ∈ range (β.coneChart E)
      exact (mem_range_coneChart β (Real.toNNReal_pos.2 (Real.exp_pos _))).2 hyβ
    · have h₁ := smoothOn_coneCoordinates b hβ' hχ E (coneCoordinates χ (β'.coneChart E)) V
        fun z hz => eqOn_coneCoordinates χ _ hz
      have h₂ := smoothOn_coneCoordinates a hψ hβ E (coneCoordinates β (ψ.coneChart E))
        (ψ.coneChart E ⁻¹' (U ∩ g ⁻¹' range (χ.coneChart E)) ∩ W)
        fun z hz => eqOn_coneCoordinates β _ hz.2
      have hz₀ : ∀ z ∈ ψ.coneChart E ⁻¹' (U ∩ g ⁻¹' range (χ.coneChart E)) ∩ W,
          β'.coneChart E (coneCoordinates β (ψ.coneChart E) z) = g (ψ.coneChart E z) :=
        fun z hz => (hcoe _).symm.trans (congrArg g (eqOn_coneCoordinates β (ψ.coneChart E) hz.2))
      refine (h₁.comp h₂ fun z hz => ?_).congr fun z hz => ?_
      · show β'.coneChart E (coneCoordinates β (ψ.coneChart E) z) ∈ range (χ.coneChart E)
        rw [hz₀ z hz]
        exact hz.1.2
      · refine hemb.injective ((hk' hz.1).trans ?_)
        refine (hz₀ z hz).symm.trans (eqOn_coneCoordinates χ (β'.coneChart E) ?_).symm
        show β'.coneChart E (coneCoordinates β (ψ.coneChart E) z) ∈ range (χ.coneChart E)
        rw [hz₀ z hz]
        exact hz.1.2

namespace ConicallySmoothStructure

/-- A space with a strictly monotone map of the cone poset of a structured space of finite rank into
its poset has larger rank. -/
theorem rank_lt_of_strictMono {L M : StratifiedSpace.{0}} (a : ConicallySmoothStructure L)
    (htop : a.1 ≠ ⊤) {r : ℕ∞} (hr : M.HasRank r) {u : WithBot L.poset → M.poset}
    (hu : StrictMono u) : a.1 < r :=
  a.2.hasRank.lt_of_strictMono htop hr hu

variable {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)

/-- A space with a structure that meets finitely many strata has, over these alone, a structure of
no larger rank with small charts in common, if each chart has one with the same image whose link
meets all its strata. -/
theorem exists_metStrata_structure {L : StratifiedSpace.{0}} (b : ConicallySmoothStructure L)
    [Finite L.metSet] (hb : ∀ η ∈ b.charts, ∃ η' ∈ b.charts,
      Function.Surjective η'.link.strat ∧ range η'.map = range η.map) :
    ∃ b' : ConicallySmoothStructure L.metStrata, b'.1 ≤ b.1 ∧
      ∀ (y : L.carrier) (N : Set L.carrier), IsOpen N → y ∈ N →
        ∃ β ∈ b'.charts, y ∈ range β.map ∧ range β.map ⊆ N ∧
          (⟨β.dim, β.link, β.str, β.map⟩ : BasicChart ConicallySmoothStructure L) ∈ b.charts := by
  classical
  let M := L.metStrata
  -- the rank
  obtain ⟨r, hr⟩ := M.exists_hasRank
  have hrb : r ≤ b.1 := hr.le_of_strictMono b.2.hasRank (u := Subtype.val) fun _ _ h => h
  -- the charts
  let A₀ : Set (BasicChart (ConicalLevel.upTo r).Str M) :=
    {η | (⟨η.dim, η.link, ConicalLevel.toStructure r η.str, η.map⟩ :
      BasicChart ConicallySmoothStructure L) ∈ b.charts ∧ Function.Surjective η.link.strat}
  -- the base of a chart on the strata met
  have hbase : ∀ η ∈ b.charts, Function.Surjective η.link.strat →
      ∃ G : StratifiedHom (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin η.dim)) η.link)
        M.strat, ⇑G.toContinuousMap = η.map ∧ Function.Injective G.base := by
    intro η hη hs
    have hsc := η.link.surjective_openConeStrat hs
    obtain ⟨he, F, hF, hFi⟩ := b.isStratifiedOpenEmbedding_map hη
    have hbmem : ∀ w, WithUpper.ofUpper (F.base w) ∈ L.metSet := fun w => by
      obtain ⟨c, rfl⟩ := hsc w
      exact ⟨_, ⟨F.toContinuousMap (0, c), rfl⟩, congrArg WithUpper.ofUpper (F.comm (0, c))⟩
    have hinj : Function.Injective F.base := fun u v h => by
      obtain ⟨c, rfl⟩ := hsc u
      obtain ⟨c', rfl⟩ := hsc v
      exact hFi ⟨(0, c), rfl⟩ ⟨(0, c'), rfl⟩ h
    have : Finite η.link.poset := by
      have := b.compactSpace_link hη
      refine Set.finite_univ_iff.1 ((η.str.finite_range_strat.image WithUpper.ofUpper).subset ?_)
      intro q _
      obtain ⟨z, hz⟩ := hs (WithUpper.toUpper q)
      exact ⟨_, mem_range_self z, congrArg WithUpper.ofUpper hz⟩
    have : Finite (WithBot η.link.poset) := inferInstanceAs (Finite (Option η.link.poset))
    refine ⟨⟨⟨η.map, he.continuous⟩, ⟨fun w => WithUpper.toUpper ⟨_, hbmem w⟩,
      continuous_of_monotone_of_finite fun u v h =>
        (monotone_of_continuous_withUpper F.base.continuous h :)⟩, fun x => ?_⟩, rfl,
      fun u v h => hinj (congrArg (fun q : WithUpper M.poset =>
        WithUpper.toUpper (WithUpper.ofUpper q : L.metSet).1) h)⟩
    refine WithUpper.ofUpper.injective (Subtype.ext ?_)
    show WithUpper.ofUpper (L.strat (η.map x)) = _
    rw [← hF]
    exact congrArg WithUpper.ofUpper (F.comm x)
  have hlt : ∀ η ∈ b.charts, Function.Surjective η.link.strat → η.str.1 < r := by
    intro η hη hs
    obtain ⟨G, -, hG⟩ := hbase η hη hs
    have hmono : StrictMono fun w : WithBot η.link.poset =>
        (WithUpper.ofUpper (G.base (WithUpper.toUpper w)) : M.poset) :=
      Monotone.strictMono_of_injective (fun u v h => monotone_of_continuous_withUpper
          G.base.continuous (show WithUpper.toUpper u ≤ WithUpper.toUpper v from h))
        fun u v h => WithUpper.toUpper.injective (hG (WithUpper.ofUpper.injective h))
    exact η.str.rank_lt_of_strictMono (ne_top_of_lt (b.rank_lt_of_mem hη)) hr hmono
  -- a basis of such charts
  have hsmall : ∀ (y : L.carrier) (N : Set L.carrier), IsOpen N → y ∈ N →
      ∃ η ∈ A₀, y ∈ range η.map ∧ range η.map ⊆ N := by
    intro y N hN hy
    obtain ⟨_, ⟨η₀, hη₀, rfl⟩, hy₀, hη₀N⟩ :=
      b.isConicallySmoothAtlas_charts.2.1.2.1.exists_subset_of_mem_open hy hN
    obtain ⟨η, hη, hs, hr'⟩ := hb η₀ hη₀
    obtain ⟨k, K, c, g⟩ := η
    obtain ⟨c', rfl⟩ := ConicalLevel.exists_toStructure_eq r c (hlt _ hη hs)
    exact ⟨⟨k, K, c', g⟩, ⟨hη, hs⟩, show y ∈ range g from hr'.symm ▸ hy₀,
      show range g ⊆ N from hr'.symm ▸ hη₀N⟩
  have hpre : (ConicalLevel.upTo r).IsPreAtlas r M A₀ := by
    refine ⟨fun η hη => b.compactSpace_link hη.1,
      fun η hη => ConicalLevel.fst_toStructure r η.str ▸ hlt _ hη.1 hη.2, fun η hη => ?_, ?_,
      fun η hη ζ hζ g hg => (ConicalLevel.isSmoothOpenEmbedding_toStructure r _ _ _ _ g).1
        (b.transition hη.1 hζ.1 g hg)⟩
    · obtain ⟨G, hG, hGi⟩ := hbase _ hη.1 hη.2
      exact ⟨b.isOpenEmbedding_map hη.1, G, hG, hGi.injOn⟩
    · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun y u hy hu => ?_
      · rintro _ ⟨η, hη, rfl⟩
        exact b.isOpenEmbedding_map hη.1 |>.isOpen_range
      · obtain ⟨η, hη, hyη, hsub⟩ := hsmall y u hu hy
        exact ⟨_, mem_image_of_mem _ hη, hyη, hsub⟩
  let i : StratifiedHom M.strat L.strat :=
    ⟨ContinuousMap.id _, ⟨fun q => WithUpper.toUpper (WithUpper.ofUpper q : L.metSet).1,
      continuous_of_monotone_of_finite fun _ _ h => h⟩, fun _ => rfl⟩
  have hC : IsCZeroStratified M := .of_isOpenEmbedding i (OrderEmbedding.subtype _)
    b.2.isCZeroStratified IsOpenEmbedding.id fun _ => rfl
  obtain ⟨A, hA⟩ := exists_atlas_superset hr hC hpre
  let b' : ConicallySmoothStructure M := ⟨r, A⟩
  refine ⟨b', hrb, fun y N hN hy => ?_⟩
  obtain ⟨η, hη, hyη, hsub⟩ := hsmall y N hN hy
  exact ⟨_, mem_image_of_mem _ (hA hη), hyη, hsub, hη.1⟩

/-- Every chart has a chart with the same image whose link meets all its strata. -/
theorem exists_chart_surjective {φ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts) :
    ∃ φ' ∈ a.charts, Function.Surjective φ'.link.strat ∧ range φ'.map = range φ.map := by
  classical
  induction hm : φ.str.1 using WellFoundedLT.induction generalizing X a φ with
  | _ m ih =>
  obtain ⟨n, L, b, f⟩ := φ
  have hL : CompactSpace L.carrier := a.compactSpace_link hφ
  have hfin : L.metSet.Finite := b.finite_range_strat.image _
  have : Finite L.metSet := hfin.to_subtype
  obtain ⟨b', hrb, hcommon⟩ := b.exists_metStrata_structure fun η hη =>
    ih η.str.1 (hm ▸ b.rank_lt_of_mem hη) b hη rfl
  let M := L.metStrata
  have hcommon' : ∀ (y : L.carrier) (N : Set L.carrier), IsOpen N → y ∈ N →
      ∃ β ∈ b.charts, y ∈ range β.map ∧ range β.map ⊆ N ∧
        (⟨β.dim, β.link, β.str, β.map⟩ : BasicChart ConicallySmoothStructure M) ∈ b'.charts :=
    fun y N hN hy => (hcommon y N hN hy).elim fun β ⟨hβ, hyβ, hsub, hβ'⟩ =>
      ⟨_, hβ', hyβ, hsub, hβ⟩
  -- the chart with the new link
  obtain ⟨he, F, hF, hFi⟩ := a.isStratifiedOpenEmbedding_map hφ
  have : Finite (WithBot L.metSet) := inferInstanceAs (Finite (Option L.metSet))
  let j : C(WithUpper (WithBot M.poset), WithUpper (WithBot L.poset)) :=
    ⟨fun w => WithUpper.toUpper ((WithUpper.ofUpper w : WithBot L.metSet).map Subtype.val),
      continuous_of_monotone_of_finite fun u v h =>
        Monotone.withBot_map (Subtype.mono_coe _) h⟩
  have hj : ∀ c : OpenCone L.carrier, j (M.openConeStrat c) = L.openConeStrat c := by
    intro c
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, ht, rfl⟩
    · rfl
    · show WithUpper.toUpper ((WithUpper.ofUpper (M.openConeStrat _) : WithBot L.metSet).map _) = _
      rw [StratifiedSpace.openConeStrat_mk _ ht.ne', StratifiedSpace.openConeStrat_mk _ ht.ne']
      rfl
  refine ⟨⟨n, M, b', f ∘ id⟩, a.comp_mem_charts hφ n b' hL
    (lt_of_le_of_lt hrb (a.rank_lt_of_mem hφ)) id ?_ ?_, L.surjective_metStrata, rfl⟩
  · refine ⟨he, ⟨⟨f, he.continuous⟩, F.base.comp j, fun x => ?_⟩, rfl, ?_⟩
    · show X.strat (f x) = F.base (j (M.openConeStrat x.2))
      rw [hj, ← show F.toContinuousMap x = f x from congrFun hF x]
      exact F.comm x
    · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
      have h' : F.base (L.openConeStrat x.2) = F.base (L.openConeStrat x'.2) := by
        rw [← hj, ← hj]
        exact h
      have h'' : L.openConeStrat x.2 = L.openConeStrat x'.2 :=
        hFi (mem_range_self x) (mem_range_self x') h'
      rw [← hj, ← hj] at h''
      exact WithUpper.ofUpper.injective (WithBot.map_injective Subtype.val_injective
        (congrArg WithUpper.ofUpper h''))
  · refine ⟨IsOpenEmbedding.id, smoothOn_id_of_common_charts b' b (Homeomorph.refl _) _ hcommon
      univ id (fun _ => rfl) (fun _ _ _ => rfl) continuous_id fun _ => .id, fun k hk => ?_⟩
    exact (smoothOn_id_of_common_charts b b' (Homeomorph.refl _) _ hcommon'
      (range id) id (fun _ => rfl) (fun _ _ _ => rfl) continuous_id fun _ => .id).congr
        fun x _ => hk x

end ConicallySmoothStructure

end Topology
