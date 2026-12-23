/-
Conically smooth open embeddings as constant families.
-/
import Canon.Lemmas.Topology.Conical.ConstantFamily
import Canon.Lemmas.Topology.Conical.Generation.LocallyBasic

/-!
# Conically smooth open embeddings are constant families of open embeddings

A compact conically smooth stratified space keeps its smooth structure when the values of the
poset that no point takes are left out, the values that are taken being finitely many. The charts
of the target of an open embedding `f` with such links give a structure on the source, through
which the defining property of `f` makes its inverse smooth in charts. So `f` is a constant
family of open embeddings.

## Main results

* `Topology.ConicallySmoothStructure.exists_pruned`: the structure on the strata that are met.
* `Topology.isOpenEmbeddingFamily_of_universal`,
  `Topology.IsConicallySmoothOpenEmbedding.isOpenEmbeddingFamily`.
-/

open Set

noncomputable section

namespace Topology

open ConicalLevel

namespace StratifiedSpace

/-- The same space over the values of the poset that are taken. -/
@[reducible]
def pruned (L : StratifiedSpace.{0}) : StratifiedSpace.{0} where
  carrier := L.carrier
  poset := {p : L.poset // WithUpper.toUpper p ∈ range L.strat}
  strat := ⟨fun x => WithUpper.toUpper ⟨WithUpper.ofUpper (L.strat x), x, rfl⟩,
    IsUpper.continuous_iff_Iic.2 fun q =>
      (isClosed_Iic (a := WithUpper.toUpper (WithUpper.ofUpper q).1)).preimage L.strat.continuous⟩
  continuous_toUpperSet := WithUpperSet.continuous_toUpperSet_iff.2 L.eventually_strat_le

theorem finite_poset_pruned {L : StratifiedSpace.{0}} (h : (range L.strat).Finite) :
    Finite L.pruned.poset :=
  (h.preimage WithUpper.toUpper.injective.injOn).to_subtype

theorem isCZeroStratified_pruned {L : StratifiedSpace.{0}} (h : (range L.strat).Finite)
    (hL : IsCZeroStratified L) : IsCZeroStratified L.pruned :=
  have := finite_poset_pruned h
  .of_isOpenEmbedding (X := L)
    ⟨ContinuousMap.id _, ⟨fun p => WithUpper.toUpper (WithUpper.ofUpper p).1,
      Topology.continuous_of_monotone_of_finite fun _ _ hab => hab⟩, fun _ => rfl⟩
    (OrderEmbedding.subtype _) hL IsOpenEmbedding.id fun _ => rfl

/-- The cone of a space is stratified over the values that are taken as the space is. -/
theorem openConeStrat_pruned_le_iff (L : StratifiedSpace.{0}) (c c' : OpenCone L.carrier) :
    L.pruned.openConeStrat c ≤ L.pruned.openConeStrat c' ↔
      L.openConeStrat c ≤ L.openConeStrat c' := by
  let v : WithBot L.pruned.poset ↪o WithBot L.poset :=
    (OrderEmbedding.subtype _).withBotMap
  have hv : ∀ c : OpenCone L.carrier, v (WithUpper.ofUpper (L.pruned.openConeStrat c)) =
      WithUpper.ofUpper (L.openConeStrat c) := fun c => by
    induction c using Quotient.inductionOn with
    | h z =>
      rcases z with _ | ⟨t, x⟩
      · rfl
      · show v (WithUpper.ofUpper (if t = 0 then _ else _)) =
          WithUpper.ofUpper (if t = 0 then _ else _)
        split_ifs <;> rfl
  exact v.le_iff_le.symm.trans
    (iff_of_eq (congrArg₂ (fun a b : WithBot L.poset => a ≤ b) (hv c) (hv c')))

theorem surjective_openConeStrat_pruned (L : StratifiedSpace.{0}) :
    Function.Surjective L.pruned.openConeStrat := fun q => by
  induction h : WithUpper.ofUpper q using WithBot.recBotCoe with
  | bot => exact ⟨OpenCone.apex, h.symm⟩
  | coe p =>
    obtain ⟨p, x, hx⟩ := p
    refine ⟨OpenCone.mk 1 x, ?_⟩
    refine (if_neg one_ne_zero).trans (Eq.trans ?_ h.symm)
    exact congrArg (fun a : L.pruned.poset => (a : WithBot L.pruned.poset)) (Subtype.ext hx)

end StratifiedSpace

/-- An open embedding of a basic which keeps the order of the strata is stratified for the strata
of its link that are met, and the rank of these is less than that of the target. -/
theorem IsStratifiedOpenEmbedding.pruned {E : Type} [TopologicalSpace E] [Nonempty E]
    {L Z : StratifiedSpace.{0}} {Y P : Type} [TopologicalSpace Y] [PartialOrder P]
    {t : C(Y, WithUpper P)} {m : E × OpenCone L.carrier → Y}
    {m' : E × OpenCone L.carrier → Z.carrier}
    (hm : IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat E L) t m)
    (hm' : IsOpenEmbedding m') (hfin : (range L.strat).Finite)
    (hle : ∀ z z', t (m z) ≤ t (m z') ↔ Z.strat (m' z) ≤ Z.strat (m' z')) :
    IsStratifiedOpenEmbedding (StratifiedSpace.basicStrat E L.pruned) Z.strat m' ∧
      ∀ r r', L.pruned.HasRank r' → Z.HasRank r → r' < r := by
  obtain ⟨-, G, hG, hinj⟩ := hm
  have hcomm : ∀ z, t (m z) = G.base (L.openConeStrat z.2) := fun z => by
    rw [← hG]
    exact G.comm z
  have hmono : ∀ z z' : E × OpenCone L.carrier,
      L.pruned.openConeStrat z.2 ≤ L.pruned.openConeStrat z'.2 →
        Z.strat (m' z) ≤ Z.strat (m' z') := fun z z' h => (hle z z').1 <| by
    rw [hcomm, hcomm]
    exact monotone_of_continuous_withUpper G.base.continuous
      ((L.openConeStrat_pruned_le_iff _ _).1 h)
  have hrefl : ∀ z z' : E × OpenCone L.carrier, Z.strat (m' z) = Z.strat (m' z') →
      L.pruned.openConeStrat z.2 = L.pruned.openConeStrat z'.2 := fun z z' h => by
    have h₁ : G.base (L.openConeStrat z.2) = G.base (L.openConeStrat z'.2) := by
      rw [← hcomm, ← hcomm]
      exact le_antisymm ((hle z z').2 h.le) ((hle z' z).2 h.ge)
    have h₂ : L.openConeStrat z.2 = L.openConeStrat z'.2 := hinj ⟨z, rfl⟩ ⟨z', rfl⟩ h₁
    exact le_antisymm ((L.openConeStrat_pruned_le_iff _ _).2 h₂.le)
      ((L.openConeStrat_pruned_le_iff _ _).2 h₂.ge)
  have hsurj : Function.Surjective fun z : E × OpenCone L.carrier =>
      L.pruned.openConeStrat z.2 := fun q => by
    obtain ⟨c, hc⟩ := L.surjective_openConeStrat_pruned q
    exact ⟨(Classical.arbitrary E, c), hc⟩
  choose sec hsec using hsurj
  change ∀ q, L.pruned.openConeStrat (sec q).2 = q at hsec
  let β : WithUpper (WithBot L.pruned.poset) → WithUpper Z.poset := fun q => Z.strat (m' (sec q))
  have hβ : Monotone β := fun q q' h => hmono _ _ (by rwa [hsec, hsec])
  have hβi : Function.Injective β := fun q q' h => by
    have := hrefl _ _ h
    rwa [hsec, hsec] at this
  have := StratifiedSpace.finite_poset_pruned hfin
  have : Finite (WithBot L.pruned.poset) := inferInstanceAs (Finite (Option L.pruned.poset))
  refine ⟨⟨hm', ⟨⟨m', hm'.continuous⟩, ⟨β, Topology.continuous_of_monotone_of_finite hβ⟩,
    fun z => ?_⟩, rfl, hβi.injOn⟩, fun r r' hr' hr => ?_⟩
  · exact le_antisymm (hmono _ _ (hsec _).ge) (hmono _ _ (hsec _).le)
  · have hs : StrictMono fun q => WithUpper.ofUpper (β (WithUpper.toUpper q)) := fun q q' h =>
      lt_of_le_of_ne (hβ h.le) fun e => h.ne (hβi e)
    exact hr'.lt_of_strictMono hr'.ne_top hr hs

/-- The identity of basics over two structures on one space. -/
theorem smoothOn_id_of_compatible {C P Q : Type} [TopologicalSpace C] [T2Space C]
    [ParacompactSpace C] [PartialOrder P] [PartialOrder Q] {s : C(C, WithUpper P)}
    {hs : Continuous fun x => WithUpperSet.toUpperSet (WithUpper.ofUpper (s x))}
    {t : C(C, WithUpper Q)}
    {ht : Continuous fun x => WithUpperSet.toUpperSet (WithUpper.ofUpper (t x))}
    (a : ConicallySmoothStructure ⟨C, P, s, hs⟩) (b : ConicallySmoothStructure ⟨C, Q, t, ht⟩)
    (h : ∀ φ ∈ a.charts, ∀ χ ∈ b.charts, ∀ (l : _ → _) U, EqOn (χ.map ∘ l) φ.map U →
      conicallySmoothLevel.SmoothOn φ.str χ.str (EuclideanSpace ℝ (Fin φ.dim))
        (EuclideanSpace ℝ (Fin χ.dim)) U l)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set (E × OpenCone C)) :
    conicallySmoothLevel.SmoothOn a b E E U fun z => z := by
  have key : ∀ φ ∈ a.charts, ∀ χ ∈ b.charts,
      ∀ (k : (E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
        (E × ℝ × EuclideanSpace ℝ (Fin χ.dim)) × OpenCone χ.link.carrier) V,
      EqOn (χ.coneChart E ∘ k) (φ.coneChart E) V →
        conicallySmoothLevel.SmoothOn φ.str χ.str (E × ℝ × EuclideanSpace ℝ (Fin φ.dim))
          (E × ℝ × EuclideanSpace ℝ (Fin χ.dim)) V k := by
    intro φ hφ χ hχ k V hk
    have : Nonempty (EuclideanSpace ℝ (Fin χ.dim) × OpenCone χ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    let T := Function.invFun χ.map ∘ φ.map
    have hT := h φ hφ χ hχ T (φ.map ⁻¹' range χ.map) fun z hz => Function.invFun_eq hz
    let ι : (E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) ≃L[ℝ] (E × ℝ) × EuclideanSpace ℝ (Fin φ.dim) :=
      (ContinuousLinearEquiv.prodAssoc ℝ E ℝ _).symm
    let κ : (E × ℝ × EuclideanSpace ℝ (Fin χ.dim)) ≃L[ℝ] (E × ℝ) × EuclideanSpace ℝ (Fin χ.dim) :=
      (ContinuousLinearEquiv.prodAssoc ℝ E ℝ _).symm
    have hmem : ∀ y ∈ V, φ.map (y.1.2.2, y.2) ∈ range χ.map := fun y hy => by
      rcases OpenCone.mk_eq_mk_iff.1 (congrArg Prod.snd (hk hy)) with ⟨-, h'⟩ | ⟨-, h'⟩
      · exact ⟨_, h'⟩
      · exact absurd h' (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'
    refine ((hT.lift ι κ).mono fun y hy => hmem y hy).congr fun y hy =>
      (isOpenEmbedding_coneChart χ (b.isOpenEmbedding_map hχ) E).injective ((hk hy).trans ?_)
    show φ.coneChart E y = χ.coneChart E (((y.1.1, y.1.2.1, (T (y.1.2.2, y.2)).1)),
      (T (y.1.2.2, y.2)).2)
    simp only [BasicChart.coneChart, Prod.mk.eta]
    exact Prod.ext rfl (congrArg (OpenCone.mk _) (Function.invFun_eq (hmem y hy)).symm)
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨continuousOn_id, fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k => .id⟩,
    fun φ hφ => ?_, fun χ hχ k hk => ?_⟩
  · exact ConicalLevel.SmoothOn.of_target
      (isOpenEmbedding_coneChart φ (a.isOpenEmbedding_map hφ) E).continuous.continuousOn
      (fun x _ => φ.snd_coneChart_ne_apex x) fun χ hχ =>
        ⟨coneCoordinates χ (φ.coneChart E), fun x hx => eqOn_coneCoordinates χ _ hx.2,
          key φ hφ χ hχ _ _ fun x hx => eqOn_coneCoordinates χ _ hx.2⟩
  · have hemb := isOpenEmbedding_coneChart χ (b.isOpenEmbedding_map hχ) E
    exact ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
      (continuousOn_id.congr hk)) (fun p hp => χ.apex_notMem_range_coneChart p hp.2)
      fun φ hφ => key φ hφ χ hχ _ _ fun x hx => hk hx

namespace ConicallySmoothStructure

variable {X Z : StratifiedSpace.{0}}

/-- A structure pulls back along an open embedding which keeps the order of the strata, when the
links of its charts have structures on the strata that they meet. -/
theorem exists_pullback (a : ConicallySmoothStructure X) {e : Z.carrier → X.carrier}
    (he : IsOpenEmbedding e)
    (hle : ∀ z z', X.strat (e z) ≤ X.strat (e z') ↔ Z.strat z ≤ Z.strat z')
    (hZ : IsCZeroStratified Z) {r : ℕ∞} (hr : Z.HasRank r)
    (hpr : ∀ φ ∈ a.charts, ∃ c : ConicallySmoothStructure φ.link.pruned,
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set (E × OpenCone φ.link.carrier)),
        conicallySmoothLevel.SmoothOn φ.str c E E U (fun z => z) ∧
          conicallySmoothLevel.SmoothOn c φ.str E E U (fun z => z)) :
    ∃ b : ConicallySmoothStructure Z, ∀ χ ∈ b.charts, ∀ φ ∈ a.charts,
      (∀ (l : _ → _) U, EqOn (φ.map ∘ l) (e ∘ χ.map) U →
        conicallySmoothLevel.SmoothOn χ.str φ.str (EuclideanSpace ℝ (Fin χ.dim))
          (EuclideanSpace ℝ (Fin φ.dim)) U l) ∧
      ∀ (l : _ → _) U, EqOn (e ∘ χ.map ∘ l) φ.map U →
        conicallySmoothLevel.SmoothOn φ.str χ.str (EuclideanSpace ℝ (Fin φ.dim))
          (EuclideanSpace ℝ (Fin χ.dim)) U l := by
  let A₀ : Set (BasicChart (upTo r).Str Z) := {ψ | ∃ φ ∈ a.charts,
    ∃ (c : (upTo r).Str φ.link.pruned)
      (m : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier → Z.carrier),
      ψ = ⟨φ.dim, φ.link.pruned, c, m⟩ ∧ e ∘ m = φ.map ∧
        ∀ U, conicallySmoothLevel.SmoothOn φ.str (toStructure r c)
            (EuclideanSpace ℝ (Fin φ.dim)) (EuclideanSpace ℝ (Fin φ.dim)) U (fun z => z) ∧
          conicallySmoothLevel.SmoothOn (toStructure r c) φ.str
            (EuclideanSpace ℝ (Fin φ.dim)) (EuclideanSpace ℝ (Fin φ.dim)) U (fun z => z)}
  have hopen : ∀ {φ : BasicChart ConicallySmoothStructure X}, φ ∈ a.charts →
      ∀ {m}, e ∘ m = φ.map → IsOpenEmbedding m := fun hφ m hm =>
    IsOpenEmbedding.of_comp m he (hm ▸ a.isOpenEmbedding_map hφ)
  have hstr : ∀ {φ : BasicChart ConicallySmoothStructure X}, φ ∈ a.charts →
      ∀ {m}, e ∘ m = φ.map →
        IsStratifiedOpenEmbedding
          (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link.pruned) Z.strat m ∧
        ∀ s s', φ.link.pruned.HasRank s' → Z.HasRank s → s' < s := fun {φ} hφ m hm =>
    have := a.compactSpace_link hφ
    (a.isStratifiedOpenEmbedding_map hφ).pruned (hopen hφ hm) φ.str.finite_range_strat fun z z' =>
      by rw [← hm]; exact hle _ _
  have hA : (upTo r).IsPreAtlas r Z A₀ := by
    refine ⟨?_, fun ψ _ => rank_lt_upTo r ψ.str, ?_,
      TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun z u hzu hu => ?_, ?_⟩
    · rintro _ ⟨φ, hφ, c, m, rfl, -⟩
      exact (a.compactSpace_link hφ :)
    · rintro _ ⟨φ, hφ, c, m, rfl, hm, -⟩
      exact (hstr hφ hm).1
    · rintro _ ⟨_, ⟨φ, hφ, c, m, rfl, hm, -⟩, rfl⟩
      exact (hopen hφ hm).isOpen_range
    · obtain ⟨_, ⟨φ, hφ, rfl⟩, hx, hsub⟩ :=
        a.isConicallySmoothAtlas_charts.2.1.2.1.exists_subset_of_mem_open
          (mem_image_of_mem e hzu) (he.isOpenMap u hu)
      choose m hm using fun w => hsub (mem_range_self (f := φ.map) w)
      obtain ⟨c, hc⟩ := hpr φ hφ
      have hm' : e ∘ m = φ.map := funext fun w => (hm w).2
      obtain ⟨c', hc'⟩ := exists_toStructure_eq r c ((hstr hφ hm').2 r _ c.2.hasRank hr)
      refine ⟨_, ⟨⟨φ.dim, φ.link.pruned, c', m⟩,
        ⟨φ, hφ, c', m, rfl, hm', fun U => hc'.symm ▸ hc _ U⟩, rfl⟩, ?_, ?_⟩
      · obtain ⟨w, hw⟩ := hx
        exact ⟨w, he.injective ((hm w).2.trans hw)⟩
      · rintro _ ⟨w, rfl⟩
        exact (hm w).1
    · rintro _ ⟨φ, hφ, c, m, rfl, hm, hc⟩ _ ⟨φ', hφ', c', m', rfl, hm', hc'⟩ g hg
      obtain ⟨hge, hgs, hgi⟩ := a.transition hφ hφ' g
        ((congrArg (· ∘ g) hm'.symm).trans ((congrArg (e ∘ ·) hg).trans hm))
      refine (isSmoothOpenEmbedding_toStructure r c c' _ _ g).1 ⟨hge, ?_, fun h hh => ?_⟩
      · exact (hc' univ).1.comp (hgs.comp (hc univ).2 (mapsTo_univ _ _)) (mapsTo_univ _ _)
      · exact (hc univ).1.comp ((hgi h hh).comp (hc' (range g)).2 fun _ hz => hz) (mapsTo_univ _ _)
  obtain ⟨A, hA₀⟩ := exists_atlas_superset hr hZ hA
  let b : ConicallySmoothStructure Z := ⟨r, A⟩
  refine ⟨b, fun χ hχ φ hφ => ⟨fun l U hl => ?_, fun l U hl => ?_⟩⟩
  all_goals
    refine ConicalLevel.SmoothOn.of_local fun x hx => ?_
    have hχe := b.isOpenEmbedding_map hχ
    have hφe := a.isOpenEmbedding_map hφ
  · obtain ⟨_, ⟨τ₀, hτ₀, rfl⟩, hxτ, -⟩ :=
      hA.isTopologicalBasis.exists_subset_of_mem_open (mem_univ (χ.map x)) isOpen_univ
    obtain ⟨ω, hω, c, m, rfl, hm, hc⟩ := hτ₀
    have hτ := mem_image_of_mem (BasicChart.mapStr fun _ => toStructure r) (hA₀
      ⟨ω, hω, c, m, rfl, hm, hc⟩)
    have : Nonempty (EuclideanSpace ℝ (Fin ω.dim) × OpenCone ω.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    refine ⟨χ.map ⁻¹' range m, (hopen hω hm).isOpen_range.preimage hχe.continuous, hxτ, ?_⟩
    let l₁ := Function.invFun m ∘ χ.map
    have hl₁ : ∀ y ∈ χ.map ⁻¹' range m, m (l₁ y) = χ.map y := fun y hy => Function.invFun_eq hy
    have hval : ∀ y ∈ U ∩ χ.map ⁻¹' range m, ω.map (l₁ y) = φ.map (l y) := fun y hy => by
      rw [← hm]
      exact (congrArg e (hl₁ y hy.2)).trans (hl hy.1).symm
    have h₁ := smoothOn_transition b hχ hτ l₁
      (U ∩ χ.map ⁻¹' range m) fun y hy => hl₁ y hy.2
    have h₂ := smoothOn_transition a hω hφ (Function.invFun φ.map ∘ ω.map)
      (ω.map ⁻¹' range φ.map) fun y hy => Function.invFun_eq hy
    refine (h₂.comp ((hc univ).2.comp h₁ (mapsTo_univ _ _)) fun y hy =>
      ⟨l y, (hval y hy).symm⟩).congr fun y hy => hφe.injective ?_
    exact (hval y hy).symm.trans (Function.invFun_eq ⟨l y, (hval y hy).symm⟩).symm
  · obtain ⟨_, ⟨τ₀, hτ₀, rfl⟩, hxτ, -⟩ :=
      hA.isTopologicalBasis.exists_subset_of_mem_open (mem_univ (χ.map (l x))) isOpen_univ
    obtain ⟨ω, hω, c, m, rfl, hm, hc⟩ := hτ₀
    have hτ := mem_image_of_mem (BasicChart.mapStr fun _ => toStructure r) (hA₀
      ⟨ω, hω, c, m, rfl, hm, hc⟩)
    have : Nonempty (EuclideanSpace ℝ (Fin ω.dim) × OpenCone ω.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    have : Nonempty (EuclideanSpace ℝ (Fin χ.dim) × OpenCone χ.link.carrier) :=
      ⟨(0, OpenCone.apex)⟩
    refine ⟨φ.map ⁻¹' range ω.map, (a.isOpenEmbedding_map hω).isOpen_range.preimage hφe.continuous,
      ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hxτ
      exact ⟨w, (congrFun hm w).symm.trans ((congrArg e hw).trans (hl hx))⟩
    let l₁ := Function.invFun ω.map ∘ φ.map
    have hl₁ : ∀ y ∈ φ.map ⁻¹' range ω.map, ω.map (l₁ y) = φ.map y :=
      fun y hy => Function.invFun_eq hy
    have hval : ∀ y ∈ U ∩ φ.map ⁻¹' range ω.map, χ.map (l y) = m (l₁ y) := fun y hy =>
      he.injective ((hl hy.1).trans ((hl₁ y hy.2).symm.trans (congrFun hm _).symm))
    have h₁ := smoothOn_transition a hφ hω l₁ (U ∩ φ.map ⁻¹' range ω.map) fun y hy => hl₁ y hy.2
    have h₂ := smoothOn_transition b hτ hχ
      (Function.invFun χ.map ∘ m) (m ⁻¹' range χ.map) fun y hy => Function.invFun_eq hy
    refine (h₂.comp ((hc univ).1.comp h₁ (mapsTo_univ _ _)) fun y hy =>
      ⟨l y, hval y hy⟩).congr fun y hy => hχe.injective ?_
    exact (hval y hy).trans (Function.invFun_eq ⟨l y, hval y hy⟩).symm

/-- A compact space has a structure over the strata that it meets with the same conical
smoothness. -/
theorem exists_pruned {L : StratifiedSpace.{0}} (a : ConicallySmoothStructure L)
    [CompactSpace L.carrier] :
    ∃ c : ConicallySmoothStructure L.pruned,
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set (E × OpenCone L.carrier)),
        conicallySmoothLevel.SmoothOn a c E E U (fun z => z) ∧
          conicallySmoothLevel.SmoothOn c a E E U (fun z => z) := by
  induction hm : a.1 using WellFoundedLT.induction generalizing L with
  | _ m ih =>
  have hfin := a.finite_range_strat
  have := StratifiedSpace.finite_poset_pruned hfin
  obtain ⟨r, hr⟩ := L.pruned.exists_hasRank
  obtain ⟨c, hc⟩ := a.exists_pullback (Z := L.pruned) (e := id) IsOpenEmbedding.id
    (fun _ _ => Iff.rfl) (StratifiedSpace.isCZeroStratified_pruned hfin a.2.isCZeroStratified) hr
    fun φ hφ =>
      have := a.compactSpace_link hφ
      ih _ (hm ▸ a.rank_lt_of_mem hφ) φ.str rfl
  exact ⟨c, fun E _ _ U =>
    ⟨smoothOn_id_of_compatible a c (fun φ hφ χ hχ l V hl => (hc χ hχ φ hφ).2 l V hl) E U,
      smoothOn_id_of_compatible c a (fun χ hχ φ hφ l V hl => (hc χ hχ φ hφ).1 l V hl) E U⟩⟩

end ConicallySmoothStructure

variable {X Y : ConicallySmoothStratifiedSpace} {f : X.carrier → Y.carrier}

/-- An open embedding `f` which is conically smooth in charts and keeps and reflects the order of
the strata is a family of open embeddings, constant in the parameter, if the identity of the source
is conically smooth from every structure on it from which `f` is. -/
theorem isOpenEmbeddingFamily_of_universal (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : IsConicallySmoothInCharts f) (hopen : IsOpenEmbedding f)
    (hle : ∀ x x', Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x') ↔
      X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x')
    (huniv : ∀ b : ConicallySmoothStructure X.toStratifiedSpace,
      IsConicallySmoothInCharts (X := ⟨X.toStratifiedSpace, b⟩) f →
        IsConicallySmoothInCharts (X := ⟨X.toStratifiedSpace, b⟩) (Y := X) id) :
    IsOpenEmbeddingFamily E fun z : E × X.carrier => f z.2 := by
  refine isOpenEmbeddingFamily_of_inverse E hf hopen hle fun χ hχ φ hφ l hl => ?_
  obtain ⟨b, hb⟩ := Y.str.exists_pullback hopen hle X.str.2.isCZeroStratified X.str.2.hasRank
    fun η hη =>
      have := Y.str.compactSpace_link hη
      η.str.exists_pruned
  have hid := huniv b (isConicallySmoothInCharts_of_smoothOn (X := ⟨X.toStratifiedSpace, b⟩)
    hopen.continuous fun η hη ψ hψ g hg => (hb η hη ψ hψ).1 g _ hg)
  refine ConicalLevel.SmoothOn.of_local fun y hy => ?_
  obtain ⟨w, hw, hwy⟩ := hy
  obtain ⟨η, hη, hwη⟩ := b.exists_mem_range_map w
  have hφe := X.str.isOpenEmbedding_map hφ
  have : Nonempty (EuclideanSpace ℝ (Fin η.dim) × OpenCone η.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  refine ⟨χ.map ⁻¹' (f '' range η.map), ((hopen.isOpenMap _
    (b.isOpenEmbedding_map hη).isOpen_range)).preimage
      (Y.str.isOpenEmbedding_map hχ).continuous, ⟨w, hwη, hwy⟩, ?_⟩
  let l₁ := Function.invFun (f ∘ η.map) ∘ χ.map
  have hl₁ : ∀ z ∈ χ.map ⁻¹' (f '' range η.map), f (η.map (l₁ z)) = χ.map z := fun z hz => by
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hz
    exact Function.invFun_eq (f := f ∘ η.map) ⟨u, hu⟩
  have h₁ := (hb η hη χ hχ).2 l₁
    (χ.map ⁻¹' (f '' range φ.map) ∩ χ.map ⁻¹' (f '' range η.map)) fun z hz => hl₁ z hz.2
  have h₂ := hid.smoothOn (X := ⟨X.toStratifiedSpace, b⟩) continuous_id (fun _ _ h => h) hη hφ
    (g := Function.invFun φ.map ∘ η.map) fun z hz => Function.invFun_eq hz
  have hval : ∀ z ∈ χ.map ⁻¹' (f '' range φ.map) ∩ χ.map ⁻¹' (f '' range η.map),
      η.map (l₁ z) = φ.map (l z) := fun z hz =>
    hopen.injective ((hl₁ z hz.2).trans (hl hz.1).symm)
  refine (h₂.comp h₁ fun z hz => ⟨l z, (hval z hz).symm⟩).congr fun z hz => hφe.injective ?_
  exact (hval z hz).symm.trans (Function.invFun_eq ⟨l z, (hval z hz).symm⟩).symm

/-- A conically smooth open embedding is a family of open embeddings, constant in the parameter. -/
theorem IsConicallySmoothOpenEmbedding.isOpenEmbeddingFamily
    (hf : IsConicallySmoothOpenEmbedding f) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsOpenEmbeddingFamily E fun z : E × X.carrier => f z.2 := by
  obtain ⟨⟨⟨⟨F, hF⟩, hcharts⟩, hemb, hrefl, huniv, -⟩, hopenMap⟩ := hf
  refine isOpenEmbeddingFamily_of_universal E hcharts (.of_isEmbedding_isOpenMap hemb hopenMap)
    (fun x x' => ⟨hrefl x x', fun h => ?_⟩) fun b hb =>
      (huniv ⟨X.toStratifiedSpace, b⟩ id
        ⟨⟨ContinuousMap.id _, ContinuousMap.id _, fun _ => rfl⟩, rfl⟩ ⟨⟨F, hF⟩, hb⟩).2
  rw [← hF, F.comm, F.comm]
  exact monotone_of_continuous_withUpper F.base.continuous h

end Topology
