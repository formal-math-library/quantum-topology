import Canon.Lemmas.Topology.Conical.Components
import Canon.Lemmas.Topology.Conical.Folds.ConeCharts
import Canon.Lemmas.Topology.Conical.Folds.WallCharts

/-!
# Open mapping cylinders of folds are conically smooth

The open mapping cylinder of a link map of manifolds with walls has four strata: the walls and their
complement, in `X₀` and in `X₁ × (0, 1)`.  It has a conically smooth structure that extends that of
`X₁ × (0, 1)`.  Off the walls of `X₀` it consists of smooth sheets.  At these walls the links are
graphs.

## Main definitions

* `Topology.Fold.offWall`: the part off the walls of `X₀`.

## Main results

* `Topology.Fold.IsFoldMap.exists_structure`: the conically smooth structure.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology

/-- The rank of a poset is read off from a height function and a chain. -/
theorem StratifiedSpace.hasRank_of_strictMono {X : StratifiedSpace.{0}} {r : ℕ} {h : X.poset → ℕ}
    (hs : StrictMono h) (hr : ∀ p, h p < r) (c : LTSeries X.poset) (hc : c.length + 1 = r) :
    X.HasRank r := by
  refine .of_nat fun m => ⟨?_, fun hm => ⟨c.take ⟨m, by omega⟩, rfl⟩⟩
  rintro ⟨c', rfl⟩
  have h₁ := (c'.map h hs).head_add_length_le_nat
  have h₂ : (c'.map h hs).last < r := hr c'.last
  have h₃ : (c'.map h hs).length = c'.length := rfl
  omega

namespace Fold

open Conical

/-- The heights of the strata of an open mapping cylinder. -/
def strataHeight (q : Fin 2 × Prop) : ℕ :=
  q.1 + (open Classical in if q.2 then 1 else 0)

theorem strictMono_strataHeight : StrictMono strataHeight := by
  rintro ⟨i, P⟩ ⟨j, Q⟩ h
  obtain ⟨⟨hij, hPQ⟩, hne⟩ := lt_iff_le_and_ne.1 h
  have h₁ : (i : ℕ) ≤ j := hij
  have h₂ : P → Q := hPQ
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all [strataHeight]

theorem strataHeight_lt (q : Fin 2 × Prop) : strataHeight q < 3 := by
  have := q.1.2
  unfold strataHeight
  split_ifs <;> omega

theorem strataHeight_ne_zero {q : Fin 2 × Prop} (hq : q ≠ (0, False)) : strataHeight q ≠ 0 := by
  obtain ⟨i, P⟩ := q
  intro h
  by_cases hP : P
  · simp [strataHeight, hP] at h
  · exact hq (by simpa [strataHeight, hP] using h)

variable {S : StratifiedSpace.{0}} {e : S.poset ≃o Fin 2 × Prop}

/-- An open mapping cylinder has rank three. -/
theorem hasRank_of_orderIso (e : S.poset ≃o Fin 2 × Prop) : S.HasRank 3 := by
  refine StratifiedSpace.hasRank_of_strictMono (h := fun q => strataHeight (e q))
    (strictMono_strataHeight.comp e.strictMono) (fun q => strataHeight_lt _)
    (((RelSeries.singleton _ (e.symm (1, True))).cons (e.symm (0, True)) ?_).cons
      (e.symm (0, False)) ?_) rfl
  · exact e.symm.strictMono (Prod.mk_lt_mk_iff_left.2 (by decide))
  · exact e.symm.strictMono (Prod.mk_lt_mk_iff_right.2 (bot_lt_top (α := Prop)))

section OffWall

variable [SecondCountableTopology S.carrier]

variable (S e) in
/-- The part of an open mapping cylinder off the walls of `X₀`. -/
def offWall : StratifiedSpace.{0} :=
  have h : Continuous fun x : {x : S.carrier // e (WithUpper.ofUpper (S.strat x)) ≠ (0, False)} =>
      WithUpperSet.toUpperSet (⟨_, x.2⟩ : {q : Fin 2 × Prop // q ≠ (0, False)}) :=
    WithUpperSet.continuous_toUpperSet_iff.2 fun x =>
      (continuous_subtype_val.tendsto x).eventually
        ((S.eventually_strat_le x.1).mono fun _ hy => e.monotone hy)
  { carrier := {x : S.carrier // e (WithUpper.ofUpper (S.strat x)) ≠ (0, False)}
    poset := {q : Fin 2 × Prop // q ≠ (0, False)}
    paracompactSpace := by
      have := TopologicalSpace.metrizableSpace_of_t3_secondCountable S.carrier
      let := TopologicalSpace.metrizableSpaceMetric S.carrier
      infer_instance
    strat := ⟨_, WithUpperSet.continuous_toUpper h⟩
    continuous_toUpperSet := h }

instance : Finite (offWall S e).poset :=
  inferInstanceAs (Finite {q : Fin 2 × Prop // q ≠ (0, False)})

theorem hasRank_offWall : (offWall S e).HasRank 2 := by
  refine StratifiedSpace.hasRank_of_strictMono
    (h := fun q : {q : Fin 2 × Prop // q ≠ (0, False)} => strataHeight q.1 - 1) (fun q q' h => ?_)
      (fun q => ?_) ((RelSeries.singleton _ ⟨(1, True), by simp⟩).cons
        (⟨(0, True), by simp⟩ : {q : Fin 2 × Prop // q ≠ (0, False)}) ?_) rfl
  · have h₁ := strictMono_strataHeight (show q.1 < q'.1 from h)
    have h₂ := strataHeight_ne_zero q.2
    show strataHeight _ - 1 < strataHeight _ - 1
    omega
  · have h₁ := strataHeight_lt q.1
    show strataHeight _ - 1 < 2
    omega
  · exact Prod.mk_lt_mk_iff_left.2 (by decide)

omit [SecondCountableTopology S.carrier] in
theorem isOpenEmbedding_offWall : IsOpenEmbedding
    (Subtype.val : {x // e (WithUpper.ofUpper (S.strat x)) ≠ (0, False)} → S.carrier) := by
  refine IsOpen.isOpenEmbedding_subtypeVal (isOpen_iff_eventually.2 fun x hx => ?_)
  filter_upwards [S.eventually_strat_le x] with y hy h
  have h' : e (WithUpper.ofUpper (S.strat x)) ≤ (0, False) := h ▸ e.monotone hy
  exact hx (le_antisymm h' ⟨Fin.zero_le _, fun h => h.elim⟩)

theorem isStratifiedOpenEmbedding_offWall :
    IsStratifiedOpenEmbedding (offWall S e).strat S.strat Subtype.val := by
  refine ⟨isOpenEmbedding_offWall, ⟨⟨Subtype.val, continuous_subtype_val⟩,
    ⟨fun q => WithUpper.toUpper (e.symm (WithUpper.ofUpper q).1), continuous_of_monotone_of_finite
      fun q q' h => e.symm.monotone h⟩, fun x => ?_⟩, rfl, fun q _ q' _ h => ?_⟩
  · exact congrArg WithUpper.toUpper (e.symm_apply_apply _).symm
  · exact WithUpper.ofUpper.injective
      (Subtype.ext (e.symm.injective (WithUpper.toUpper.injective h)))

end OffWall

/-- A stratified cone whose strata lie above the walls of `X₀` has its strata in the cylinder. -/
theorem exists_base_of_orderIso (e : S.poset ≃o Fin 2 × Prop) {Λ : StratifiedSpace.{0}}
    [Finite Λ.poset] (q : Λ.poset ↪o {q : Fin 2 × Prop // q ≠ (0, False)}) :
    ∃ base : C(WithUpper (WithBot Λ.poset), WithUpper S.poset), Function.Injective base ∧
      base (WithUpper.toUpper ⊥) = WithUpper.toUpper (e.symm (0, False)) ∧
        ∀ x : Λ.poset, base (WithUpper.toUpper x) = WithUpper.toUpper (e.symm (q x).1) := by
  let f : WithBot Λ.poset → S.poset := WithBot.recBotCoe (e.symm (0, False)) fun x => e.symm (q x).1
  have hf : Monotone f := by
    intro x y hxy
    induction x using WithBot.recBotCoe with
    | bot => exact e.symm_apply_le.2 ⟨Fin.zero_le _, fun h => h.elim⟩
    | coe x =>
      induction y using WithBot.recBotCoe with
      | bot => exact absurd hxy (WithBot.not_coe_le_bot x)
      | coe y => exact e.symm.monotone (q.monotone (WithBot.coe_le_coe.1 hxy))
  have hfi : Function.Injective f := by
    intro x y hxy
    induction x using WithBot.recBotCoe with
    | bot =>
      induction y using WithBot.recBotCoe with
      | bot => rfl
      | coe y => exact absurd (e.symm.injective hxy).symm (q y).2
    | coe x =>
      induction y using WithBot.recBotCoe with
      | bot => exact absurd (e.symm.injective hxy) (q x).2
      | coe y => exact congrArg _ (q.injective (Subtype.ext (e.symm.injective hxy)))
  have : Finite (WithBot Λ.poset) := inferInstanceAs (Finite (Option _))
  exact ⟨⟨fun x => WithUpper.toUpper (f (WithUpper.ofUpper x)), continuous_of_monotone_of_finite
    fun x y h => hf h⟩, fun x y hxy => hfi hxy, rfl, fun _ => rfl⟩

variable {n : ℕ} {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] {X₀ A₀ : Set V'}
  {X₁ U A : Set V} {p : V → V'}

/-- **Open mapping cylinders of link maps are conically smooth.**  The charts of `X₁ × (0, 1)` are
charts of the structure, and every point of `X₀` lies on the cone-locus of a chart that is smooth
there and has a radial derivative. -/
theorem IsFoldMap.exists_structure (hp : IsFoldMap n X₀ A₀ X₁ U A p) (e : S.poset ≃o Fin 2 × Prop)
    {i₀ : X₀ → S.carrier} {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → S.carrier}
    (h : IsOpenCylinder X₀ X₁ U p i₀ i₁)
    (h₀ : ∀ x, e (WithUpper.ofUpper (S.strat (i₀ x))) = (0, x.1 ∉ A₀))
    (h₁ : ∀ z, e (WithUpper.ofUpper (S.strat (i₁ z))) = (1, z.1.1 ∉ A))
    {W : Set (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ))} (hW : IsClosed W) (hWA : W = {z | z.1.1 ∈ A})
    (hX₁ : ∀ x, ∀ O ∈ 𝓝 x, ∃ φ ∈ wallCharts hW, x ∈ range φ.map ∧ range φ.map ⊆ O) :
    ∃ s : ConicallySmoothStructure S,
      (∀ φ ∈ wallCharts hW, (⟨φ.dim, φ.link, φ.str, i₁ ∘ φ.map⟩ :
        BasicChart ConicallySmoothStructure S) ∈ s.charts) ∧
      ∀ x, ∃ φ ∈ s.charts, (∃ u, φ.map (u, OpenCone.apex) = i₀ x) ∧
        IsConeChart i₀ i₁ univ φ.map := by
  have := FiniteDimensional.proper_real V
  have := FiniteDimensional.proper_real V'
  have := h.secondCountableTopology hp.exists_isOpen hp.contDiffOn.continuousOn
  obtain ⟨Z, hZ, hA⟩ := hp.exists_isClosed
  -- the part off the walls of `X₀`
  let T := offWall S e
  let ι : T.carrier → S.carrier := Subtype.val
  let j₀ (x : (X₀ \ A₀ : Set V')) : T.carrier := ⟨i₀ ⟨x, x.2.1⟩, by simpa [h₀] using x.2.2⟩
  let j₁ (z : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ))) : T.carrier := ⟨i₁ z, by simp [h₁]⟩
  have hr (x : X₀) (hx : i₀ x ∈ range ι) : x.1 ∉ A₀ := by
    obtain ⟨t, ht⟩ := hx
    simpa [show t.1 = i₀ x from ht, h₀] using t.2
  have hT := h.of_isOpenEmbedding hp.mapsTo hZ hA (ι := ι) isOpenEmbedding_offWall (j₀ := j₀)
    (j₁ := j₁) (fun _ => rfl) (fun _ => rfl) hr
  have hUA : Disjoint (U ∩ p ⁻¹' (X₀ \ A₀)) A :=
    disjoint_left.2 fun y hy hyA => hy.2.2 (hp.mapsTo_wall ⟨hy.1, hyA⟩)
  have hU :=
    exists_isOpen_inter_preimage hp.exists_isOpen hp.contDiffOn.continuousOn hp.mapsTo hZ hA
  have hpU := hp.contDiffOn.mono (inter_subset_left (t := p ⁻¹' (X₀ \ A₀)))
  have hpX : MapsTo p (U ∩ p ⁻¹' (X₀ \ A₀)) (X₀ \ A₀) := fun x hx => hx.2
  have hX₀ (x) (hx : x ∈ X₀ \ A₀) := (hp.isEvenAt x hx).sdiff hZ hA hx.2
  obtain ⟨s, hs₁, hs₀⟩ := hT.exists_structure (A := A) hasRank_offWall hU hUA hpU hpX
    (a := (⟨(0, True), by simp⟩ : {q : Fin 2 × Prop // q ≠ (0, False)}))
    (b := (⟨(1, False), by simp⟩ : {q : Fin 2 × Prop // q ≠ (0, False)}))
    (c := (⟨(1, True), by simp⟩ : {q : Fin 2 × Prop // q ≠ (0, False)}))
    (show (0, True) < (1, True) from Prod.mk_lt_mk_iff_left.2 (by decide))
    (show (1, False) < (1, True) from Prod.mk_lt_mk_iff_right.2 (bot_lt_top (α := Prop)))
    (fun x => congrArg WithUpper.toUpper (Subtype.ext ((h₀ _).trans (by simp [x.2.2]))))
    (fun z => congrArg WithUpper.toUpper
      (Subtype.ext ((h₁ _).trans (by split_ifs with h <;> simp [h])))) hX₀ hW hWA hX₁
  -- the parametrisations at the walls
  let Φ : S.carrier → V' × ℝ × V := Function.extend i₀ (fun x => (x.1, 0, 0))
    (Function.extend i₁ (fun z => (p z.1.1, z.1.2, z.1.2 • z.1.1)) 0)
  have hΦ₀ (x) : Φ (i₀ x) = (x.1, 0, 0) := h.injective.extend_apply _ _ x
  have hΦ₁ (z) : Φ (i₁ z) = (p z.1.1, z.1.2, z.1.2 • z.1.1) :=
    (Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => h.range_eq.le ⟨x, rfl⟩ ⟨z, hx.symm⟩).trans
      (h.isOpenEmbedding.injective.extend_apply _ _ z)
  let Y : ConicallySmoothStratifiedSpace := ⟨T, s⟩
  have hY : Y.rank = 2 := s.2.hasRank.unique hasRank_offWall
  choose Λ η ψ q D c v hΛ hrk hη hψb hψ hψT hoff hD hD' hc hv hcv using
    fun b : {b : X₀ // b.1 ∈ A₀} => h.exists_wallBasic hp Y (ι := ι) isOpenEmbedding_offWall
      (j₀ := j₀) (j₁ := j₁) (fun _ => rfl) (fun _ => rfl) hr hW hWA hs₁ hs₀ hΦ₀ hΦ₁ b.2
  have hst (b) : ∃ base : C(WithUpper (WithBot (Λ b).toStratifiedSpace.poset), WithUpper S.poset),
      InjOn base (range (Λ b).toStratifiedSpace.openConeStrat) ∧ ∀ z ∈ basicPart n _ (η b),
        S.strat (ψ b z) = base ((Λ b).toStratifiedSpace.openConeStrat z.2) := by
    have : Finite Y.toStratifiedSpace.poset := inferInstanceAs (Finite (offWall S e).poset)
    have : Finite (Λ b).toStratifiedSpace.poset := .of_equiv _ (q b).symm.toEquiv
    obtain ⟨base, hbi, hb₀, hb⟩ := exists_base_of_orderIso e (q b).toOrderEmbedding
    refine ⟨base, hbi.injOn, fun z hz => ?_⟩
    obtain ⟨u, a⟩ := z
    rcases OpenCone.eq_apex_or_eq_mk a with rfl | ⟨a, x, ha, rfl⟩
    · obtain ⟨-, hcA, hX, he⟩ := hcv b u hz.1
      refine Eq.trans (WithUpper.ofUpper.injective (e.injective ?_)) hb₀.symm
      refine (congrArg (fun x => e (WithUpper.ofUpper (S.strat x))) he).trans ((h₀ _).trans
        (Eq.trans ?_ (e.apply_symm_apply (0, False)).symm))
      simp [hcA]
    · obtain ⟨t, ht, htq⟩ := hψT b u a x hz.1 ha hz.2
      rw [ht, StratifiedSpace.openConeStrat_mk _ ha.ne']
      refine Eq.trans (congrArg WithUpper.toUpper ?_) (hb _).symm
      exact (e.symm_apply_apply _).symm.trans (congrArg (fun q => e.symm q.1) htq)
  have hcov (x) (hx : x ∉ range ι) : ∃ b, x ∈ ψ b '' basicPart n _ (η b) := by
    have hx' : e (WithUpper.ofUpper (S.strat x)) = (0, False) :=
      not_not.1 fun h => hx ⟨⟨x, h⟩, rfl⟩
    by_cases hx₁ : x ∈ range i₁
    · obtain ⟨z, rfl⟩ := hx₁
      simp [h₁] at hx'
    · obtain ⟨b, rfl⟩ := h.range_eq.ge hx₁
      have hb : b.1 ∈ A₀ := by simpa [h₀] using hx'
      exact ⟨⟨b, hb⟩, (0, OpenCone.apex), ⟨by simpa using hη _, by simpa using hη _⟩, hψb _⟩
  have hloc (b) (z) (hz : z ∈ basicPart n _ (η b)) : ψ b z ∈ range ι ↔ z.2 ≠ OpenCone.apex := by
    obtain ⟨u, a⟩ := z
    rcases OpenCone.eq_apex_or_eq_mk a with rfl | ⟨a, x, ha, rfl⟩
    · obtain ⟨-, hcA, hX, he⟩ := hcv b u hz.1
      exact iff_of_false (fun h' => hr _ (he ▸ h') hcA) (fun h' => h' rfl)
    · obtain ⟨t, ht, -⟩ := hψT b u a x hz.1 ha hz.2
      exact iff_of_true ⟨t, ht.symm⟩ (OpenCone.mk_eq_apex_iff.not.2 ha.ne')
  have hcc (b b') (u) (hu : ‖u‖ < η b) (z) (hz : z ∈ basicPart n _ (η b'))
      (he : ψ b' z = ψ b (u, OpenCone.apex)) : z.2 = OpenCone.apex ∧ c b' z.1 = c b u := by
    obtain ⟨-, hcA, hX, he'⟩ := hcv b u hu
    have h₁ : z.2 = OpenCone.apex := by
      by_contra h'
      exact hr _ (he' ▸ he ▸ (hloc b' z hz).2 h') hcA
    obtain ⟨u', a'⟩ := z
    obtain rfl : a' = OpenCone.apex := h₁
    obtain ⟨-, -, hX', he''⟩ := hcv b' u' hz.1
    exact ⟨rfl, congrArg Subtype.val (h.injective (he''.symm.trans (he.trans he')))⟩
  obtain ⟨s', hs', hs''⟩ := ConicallySmoothStructure.exists_extension (hasRank_of_orderIso e)
    (Y := Y) (hY.trans_le (by norm_num)) isStratifiedOpenEmbedding_offWall (n := fun _ => n)
    (L := Λ) (fun b => by rw [hrk, hY]; norm_num) (O := fun b => basicPart n _ (η b)) (ψ := ψ)
    (fun b => isOpen_basicPart) hψ hst hcov hloc hoff fun b b' g hg k =>
      conicallyContDiffAlong_change (hψ b) (hψ b') (hD b) (hD b') (hD' b') (hc b) (hv b')
        (fun u hu => (hcv b' u hu).1) (hcc b b') hg k
  refine ⟨s', fun φ hφ => hs' _ (hs₁ φ hφ), fun x => ?_⟩
  by_cases hx : x.1 ∈ A₀
  · let b : {b : X₀ // b.1 ∈ A₀} := ⟨x, hx⟩
    obtain ⟨r, ε, hr', hε, hsub⟩ := exists_ball_shrink_subset (X := (Λ b).carrier)
      (0 : EuclideanSpace ℝ (Fin n)) (N := basicPart n _ (η b))
        (isOpen_basicPart.mem_nhds ⟨by simpa using hη _, by simpa using hη _⟩)
    obtain ⟨hσ, hσs⟩ := (Λ b).str.isSmoothOpenEmbedding_ball_shrink
      (0 : EuclideanSpace ℝ (Fin n)) hr' hε
    have hball {u : EuclideanSpace ℝ (Fin n)}
        (hu : (u, OpenCone.apex) ∈ basicPart n (Λ b).carrier (η b)) : u ∈ Metric.ball 0 (η b) :=
      mem_ball_zero_iff.2 hu.1
    refine ⟨_, hs'' b n (Λ b) _ inferInstance (by rw [hrk, hY]; norm_num) hσ hσs
      (range_subset_iff.2 hsub), ⟨0, Eq.trans (congrArg (ψ b) ?_) (hψb b)⟩, ?_⟩
    · simp only [OpenPartialHomeomorph.univBall_apply_zero, shrink_apex]
    · refine IsConeChart.comp (O := basicPart n _ (η b)) (ψ := ψ b) ⟨⟨c b, v b,
        (hc b).mono fun u hu => hball hu, (hv b).mono (image_mono fun u hu => hball hu),
          fun u hu => ⟨(hcv b u hu.1).1, (hcv b u hu.1).2.2⟩⟩, Φ, D b, hΦ₀, fun z => by rw [hΦ₁],
            hD b, fun u hu => hD' b u hu.1⟩ hσ hσs (range_subset_iff.2 hsub)
              ⟨(0, OpenCone.apex), ?_⟩
      simp only [shrink_apex]
  · obtain ⟨k, ψ', hψ', ⟨⟨q', a⟩, hz⟩⟩ := (hX₀ x ⟨x.2, hx⟩).exists_isSheetChart (A := A) hT hU hUA
      hpU hpX (x := ⟨x.1, x.2, hx⟩)
    obtain rfl : a = OpenCone.apex := by_contra fun ha =>
      hT.range_eq.le ⟨_, rfl⟩ (hz ▸ (hψ'.apply_mem_range_iff hT (q', a)).2 ha)
    exact ⟨_, hs' _ (hs₀ k ψ' hψ'), ⟨q', congrArg ι hz⟩, hψ'.isConeChart (ι := ι) (i₁ := i₁) hT hU
      hpU (fun x => ⟨x.2.1, rfl⟩) (fun _ => rfl) hΦ₀ hΦ₁⟩

end Fold

end Topology
