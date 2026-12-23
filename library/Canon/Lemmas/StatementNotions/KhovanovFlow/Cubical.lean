/-
Framed immersions over a framed embedding of the cube flow category.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Pullback
import Canon.Lemmas.StatementNotions.KhovanovFlow.Thickening.Chain

/-!
# Framed immersions over a framed embedding of the cube flow category

A framed embedding of the cube flow category has tubes around its points. The pull-back of this
framing to the flow category of a diagram remains a framing when every point is moved within its
tube, by numbers that are additive for the composition. All the framings on the way form a tubular
family.

## Main definitions

* `StatementNotions.KhovanovFlow.displace T κ hκ`: the pull-back, moved by the numbers `κ`.

## Main results

* `StatementNotions.KhovanovFlow.isTubular_displace`: the framings on the way form a tubular family.
* `StatementNotions.KhovanovFlow.exists_displace_eq`: every framing over the cube whose points lie in
  the tubes is of this kind.
* `StatementNotions.KhovanovFlow.exists_isTubular_pullback`: it is the end of a tubular family that
  starts at the pull-back.
-/

universe v u

open CategoryTheory Filter Topology

namespace StatementNotions.KhovanovFlow

section Trans

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ} {N : ℕ}
  {d : Fin N → ℕ} {I I' : unitInterval → FlowFraming C g d}

open Classical in
/-- Two tubular families with a common member at one parameter make up a tubular family. -/
theorem IsTubular.ite (hI : IsTubular I) (hI' : IsTubular I') {c : unitInterval}
    (h : I c = I' c) : IsTubular fun t => if t ≤ c then I t else I' t where
  continuous_immersion x y := by
    have h₁ : Continuous fun z : unitInterval × (x ⟶ y) =>
        if z.1 ≤ c then (I z.1).immersion z.2 else (I' z.1).immersion z.2 :=
      (hI.continuous_immersion x y).if_le (hI'.continuous_immersion x y) continuous_fst
        continuous_const fun z hz => by rw [hz, h]
    convert h₁ using 2 with z
    split_ifs <;> rfl
  continuous_frame x y k := by
    have h₁ : Continuous fun z : unitInterval × (x ⟶ y) =>
        if z.1 ≤ c then (I z.1).frame z.2 k else (I' z.1).frame z.2 k :=
      (hI.continuous_frame x y k).if_le (hI'.continuous_frame x y k) continuous_fst
        continuous_const fun z hz => by rw [hz, h]
    convert h₁ using 2 with z
    split_ifs <;> rfl
  injective_near x y t f := by
    obtain ⟨U, hU, h₁⟩ := hI.injective_near x y t f
    obtain ⟨U', hU', h₂⟩ := hI'.injective_near x y t f
    refine ⟨U ∩ U', inter_mem hU hU', fun s f₁ b₁ f₂ b₂ h₃ h₄ h₅ => ?_⟩
    beta_reduce at h₅
    split_ifs at h₅
    · exact h₁ s f₁ b₁ f₂ b₂ h₃.1 h₄.1 h₅
    · exact h₂ s f₁ b₁ f₂ b₂ h₃.2 h₄.2 h₅
  nonneg_near x y i t f := by
    filter_upwards [hI.nonneg_near x y i t f, hI'.nonneg_near x y i t f] with w h₁ h₂
    split_ifs
    exacts [h₁, h₂]

/-- Two tubular families, one after the other. -/
theorem IsTubular.exists_trans (hI : IsTubular I) (hI' : IsTubular I') (h : I 1 = I' 0) :
    ∃ H : unitInterval → FlowFraming C g d, IsTubular H ∧ H 0 = I 0 ∧ H 1 = I' 1 := by
  let φ (t : unitInterval) : unitInterval := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let ψ (t : unitInterval) : unitInterval := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have hφ : Continuous φ := continuous_projIcc.comp (by fun_prop)
  have hψ : Continuous ψ := continuous_projIcc.comp (by fun_prop)
  let c : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have h₁ : φ c = 1 := Set.projIcc_of_right_le _ (by norm_num [c])
  have h₂ : ψ c = 0 := Set.projIcc_of_le_left _ (by norm_num [c])
  refine ⟨_, (hI.comp hφ).ite (hI'.comp hψ) (c := c) (by rw [h₁, h₂, h]), ?_, ?_⟩
  · exact (if_pos (show (0 : unitInterval) ≤ c from c.2.1)).trans
      (congrArg I (Set.projIcc_of_le_left _ (by norm_num)))
  · exact (if_neg fun h' : (1 : ℝ) ≤ 1 / 2 => absurd h' (by norm_num)).trans
      (congrArg I' (Set.projIcc_of_right_le _ (by norm_num)))

end Trans

section Displace

variable {n N b : ℕ} {d : Fin N → ℕ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u}}
  {J : FlowFraming (CubeFlowCategory.{u} n) (FlowCategory.level b) d} (T : J.Thickening)
  {κ : Shift (FlowCategory F) (FlowCategory.level b) d}

/-- Where the coordinate `rᵢ` of the immersion is zero, it is zero in the whole tube. -/
theorem tube_inl_eq_zero {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
    {g : C → ℕ} (I : FlowFraming C g d) {x y : C} (f : x ⟶ y) {i : Fin N}
    (hi : I.immersion f (.inl i) = 0) (c : (Σ i : Fin N, Fin (d i)) → ℝ) :
    I.tube f c (.inl i) = 0 := by
  rw [tube_apply, hi, zero_add]
  exact Finset.sum_eq_zero fun k _ => by rw [frame_inl_eq_zero I f hi k, mul_zero]

/-- The points of the tube of a composite are the sums of points of the two tubes. -/
theorem tube_comp_add {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
    {g : C → ℕ} (I : FlowFraming C g d) {x y z : C} (f : x ⟶ y) (h : y ⟶ z)
    {a c : (Σ i : Fin N, Fin (d i)) → ℝ} (ha : ∀ k, ¬ (g y ≤ k.1 ∧ k.1 < g x) → a k = 0)
    (hc : ∀ k, ¬ (g z ≤ k.1 ∧ k.1 < g y) → c k = 0) :
    I.tube (f ≫ h) (a + c) = I.tube f a + I.tube h c := by
  rw [I.tube_comp]
  refine congrArg₂ _ (I.tube_congr _ fun k hk _ => ?_) (I.tube_congr _ fun k _ hk => ?_)
  · rw [Pi.add_apply, hc k fun h' => h'.2.not_ge hk, add_zero]
  · rw [Pi.add_apply, ha k fun h' => h'.1.not_gt hk, zero_add]

/-- The points of the tubes depend continuously on the morphism and the numbers. -/
theorem continuous_tube_toCube (J : FlowFraming (CubeFlowCategory.{u} n) (FlowCategory.level b) d)
    (x y : FlowCategory F) : Continuous fun z : (x ⟶ y) × ((Σ i : Fin N, Fin (d i)) → ℝ) =>
      J.tube ((FlowCategory.toCube F).map z.1) z.2 :=
  (((J.continuous_immersion _ _).comp (FlowCategory.continuous_toCube x y)).comp
    continuous_fst).add (continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp continuous_snd).smul (((J.continuous_frame _ _ k).comp
        (FlowCategory.continuous_toCube x y)).comp continuous_fst))

/-- The pull-back of a framing of the cube flow category to the flow category of a diagram, with
every point moved within its tube by the numbers `κ`. -/
noncomputable def displace
    (hκ : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) k, |κ.shift f k| ≤ T.radius) :
    FlowFraming (FlowCategory F) (FlowCategory.level b) d :=
  { J.pullback F with
    immersion := fun _ _ f => J.tube ((FlowCategory.toCube F).map f) (κ.shift f)
    continuous_immersion := fun x y => (continuous_tube_toCube J x y).comp
      (continuous_id.prodMk (κ.continuous_shift x y))
    isBetween_immersion := fun _ _ f => J.isBetween_tube ((FlowCategory.toCube F).map f) _
    immersion_comp := fun x y z f h => by
      rw [Functor.map_comp, κ.shift_comp]
      exact tube_comp_add J _ _ (κ.shift_eq_zero f) (κ.shift_eq_zero h)
    immersion_nonneg := fun x y f i => by
      by_cases h : y.level b < i ∧ i < x.level b
      · exact (T.tube_nonneg ((FlowCategory.toCube F).map f) _ (h.1.trans h.2) (hκ f) i).1
      · exact ((J.isBetween_tube ((FlowCategory.toCube F).map f) _).1 i h).ge
    immersion_eq_zero_iff := fun x y f i h₁ h₂ =>
      Iff.trans ⟨(T.tube_nonneg ((FlowCategory.toCube F).map f) _ (h₁.trans h₂) (hκ f) i).2,
        fun h => tube_inl_eq_zero J _ h _⟩ ((J.pullback F).immersion_eq_zero_iff f i h₁ h₂) }

/-- The points of the tubes of the moved framing. -/
theorem tube_displace (hκ : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) k, |κ.shift f k| ≤ T.radius)
    {x y : FlowCategory F} (f : x ⟶ y) (c : (Σ i : Fin N, Fin (d i)) → ℝ) :
    (displace T hκ).tube f c = J.tube ((FlowCategory.toCube F).map f) (κ.shift f + c) := by
  simp only [FlowFraming.tube, Pi.add_apply, add_smul, Finset.sum_add_distrib, ← add_assoc]
  rfl

/-- The multiples of small numbers by a number of the unit interval are small. -/
theorem abs_smul_shift_le {r : ℝ}
    (hκ : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) k, |κ.shift f k| ≤ r) (t : unitInterval)
    ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (k : Σ i : Fin N, Fin (d i)) :
    |((t : ℝ) • κ).shift f k| ≤ r := by
  change |(t : ℝ) * κ.shift f k| ≤ r
  rw [abs_mul, abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans (hκ f k)

/-- The moved points remain within the tubes when they are moved a little more. -/
theorem eventually_abs_shift_add_lt
    (hκ : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) k, |κ.shift f k| < T.radius) {x y : FlowCategory F}
    (t : unitInterval) (f : x ⟶ y) :
    ∀ᶠ w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval × (x ⟶ y) in 𝓝 (0, t, f),
      ∀ k, |((w.2.1 : ℝ) • κ).shift w.2.2 k + w.1 k| < T.radius := by
  refine eventually_all.2 fun k => ?_
  have h₁ : Continuous fun w : ((Σ i : Fin N, Fin (d i)) → ℝ) × unitInterval × (x ⟶ y) =>
      |(w.2.1 : ℝ) * κ.shift w.2.2 k + w.1 k| :=
    ((((continuous_subtype_val.comp continuous_fst).mul (((continuous_apply k).comp
      (κ.continuous_shift x y)).comp continuous_snd)).comp continuous_snd).add
        ((continuous_apply k).comp continuous_fst)).abs
  refine h₁.continuousAt.eventually_lt continuousAt_const ?_
  change |(t : ℝ) * κ.shift f k + 0| < T.radius
  rw [add_zero, abs_mul, abs_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans_lt (hκ f k)

/-- Morphisms of one sheet are determined by their images in the cube flow category. -/
theorem eq_of_toCube_eq {x y : FlowCategory F} {f f' : x ⟶ y} (h : f.1 = f'.1)
    (h' : (FlowCategory.toCube F).map f = (FlowCategory.toCube F).map f') : f = f' :=
  Prod.ext h (congrArg
    (fun f : (FlowCategory.toCube F).obj x ⟶ (FlowCategory.toCube F).obj y => f.2) h')

/-- **Moving the points within their tubes is a tubular family.** -/
theorem isTubular_displace (hκ : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) k,
      |κ.shift f k| < T.radius) : IsTubular fun t : unitInterval =>
    displace T (abs_smul_shift_le (fun _ _ f k => (hκ f k).le) t) where
  continuous_immersion x y := (continuous_tube_toCube J x y).comp (continuous_snd.prodMk
    ((continuous_subtype_val.comp continuous_fst).smul
      ((κ.continuous_shift x y).comp continuous_snd)))
  continuous_frame x y k := ((J.continuous_frame _ _ k).comp
    (FlowCategory.continuous_toCube x y)).comp continuous_snd
  injective_near x y t f := by
    have hc : Continuous fun w : unitInterval × (x ⟶ y) ×
        (FrameIndex d (y.level b) (x.level b) → ℝ) => (extendFrame w.2.2, w.1, w.2.1) := by
      have : Continuous fun c : FrameIndex d (y.level b) (x.level b) → ℝ => extendFrame c := by
        refine continuous_pi fun k => ?_
        unfold extendFrame
        split_ifs <;> fun_prop
      fun_prop
    have h0 : (extendFrame (0 : FrameIndex d (y.level b) (x.level b) → ℝ), t, f) = (0, t, f) := by
      congr 1
      funext k
      exact (dite_eq_ite ..).trans (ite_self _)
    have hs : Continuous fun w : unitInterval × (x ⟶ y) ×
        (FrameIndex d (y.level b) (x.level b) → ℝ) => w.2.1.1 :=
      (continuous_fst (X := x.Sheet y)).comp (continuous_fst.comp continuous_snd)
    have hs' := hs.continuousAt (x := (t, f, 0)) |>.eventually
      ((isOpen_discrete ({f.1} : Set (x.Sheet y))).mem_nhds (Set.mem_singleton f.1))
    refine ⟨_, hs'.and ((hc.tendsto (t, f, 0)).eventually
      (h0 ▸ eventually_abs_shift_add_lt T hκ t f)), fun s f₁ b₁ f₂ b₂ h₁ h₂ h => ?_⟩
    simp only [tube_displace] at h
    have h₃ : f₁.1 = f₂.1 := h₁.1.trans h₂.1.symm
    by_cases hxy : y.level b < x.level b
    · obtain ⟨h₄, h₅⟩ := T.tube_injective _ _ _ _ rfl rfl hxy (fun k => (h₁.2 k).le)
        (fun k => (h₂.2 k).le) h
      obtain rfl := eq_of_toCube_eq h₃
        (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h₄).2)).2)
      refine ⟨rfl, funext fun k => ?_⟩
      have h₆ : extendFrame b₁ k.1 = extendFrame b₂ k.1 := add_left_cancel (h₅ k k.2.1 k.2.2)
      rwa [extendFrame, extendFrame, dif_pos k.2, dif_pos k.2] at h₆
    · refine ⟨?_, funext fun k => absurd (k.2.1.trans_lt k.2.2) hxy⟩
      have h₄ := ((J.pullback F).eq_id_or_lt f₁).resolve_right hxy
      have h₅ := ((J.pullback F).eq_id_or_lt f₂).resolve_right hxy
      exact eq_of_heq (Sigma.mk.inj (h₄.trans h₅.symm)).2
  nonneg_near x y i t f := by
    filter_upwards [eventually_abs_shift_add_lt T hκ t f] with w hw
    simp only [tube_displace]
    by_cases h : y.level b < i ∧ i < x.level b
    · have h₁ := T.tube_nonneg ((FlowCategory.toCube F).map w.2.2) _ (h.1.trans h.2)
        (fun k => (hw k).le) i
      exact ⟨h₁.1, fun h₂ => tube_inl_eq_zero J _ (h₁.2 h₂) _⟩
    · exact ⟨((J.isBetween_tube ((FlowCategory.toCube F).map w.2.2) _).1 i h).ge, fun _ =>
        (J.isBetween_tube ((FlowCategory.toCube F).map w.2.2) _).1 i h⟩

/-- A map to a compact set is continuous if its graph is closed. -/
theorem continuous_of_isClosed_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {f : X → Y} (hf : ∀ x, f x ∈ K)
    (h : IsClosed {z : X × K | f z.1 = z.2}) : Continuous f := by
  have := isCompact_iff_compactSpace.1 hK
  refine continuous_iff_isClosed.2 fun C hC => ?_
  convert isClosedMap_fst_of_compactSpace _ (h.inter (hC.preimage
    (continuous_subtype_val.comp (continuous_snd (X := X) (Y := K))))) using 1
  ext x
  refine ⟨fun hx => ⟨(x, ⟨f x, hf x⟩), ⟨rfl, hx⟩, rfl⟩, ?_⟩
  rintro ⟨z, ⟨h₁, h₂⟩, rfl⟩
  change f z.1 ∈ C
  rw [h₁]
  exact h₂

/-- **A framing over the cube is a moved pull-back.** Let the points of a framing of the flow
category of a diagram lie in the tubes of a framing of the cube flow category, and let its frame be
pulled back from the cube. Then it is the pull-back with the points moved. -/
theorem exists_displace_eq {I : FlowFraming (FlowCategory F) (FlowCategory.level b) d}
    (h : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y),
      I.frame f = J.frame ((FlowCategory.toCube F).map f) ∧ ∃ c : (Σ i : Fin N, Fin (d i)) → ℝ,
        (∀ k, |c k| < T.radius) ∧ I.immersion f = J.tube ((FlowCategory.toCube F).map f) c) :
    ∃ (κ : Shift (FlowCategory F) (FlowCategory.level b) d)
      (hκ : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) k, |κ.shift f k| < T.radius),
      displace T (fun _ _ f k => (hκ f k).le) = I := by
  classical
  choose h₀ c hc hI using h
  -- the numbers of the levels between those of the two objects
  let κ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (k : Σ i : Fin N, Fin (d i)) : ℝ :=
    if y.level b ≤ k.1 ∧ k.1 < x.level b then c f k else 0
  have hκ₀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) k (hk : ¬ (y.level b ≤ k.1 ∧ k.1 < x.level b)) :
      κ f k = 0 := if_neg hk
  have hκ ⦃x y : FlowCategory F⦄ (f : x ⟶ y) k : |κ f k| < T.radius := by
    by_cases hk : y.level b ≤ k.1 ∧ k.1 < x.level b
    · exact (congrArg abs (if_pos hk)).trans_lt (hc f k)
    · rw [hκ₀ f k hk, abs_zero]
      exact T.radius_pos
  have hκI ⦃x y : FlowCategory F⦄ (f : x ⟶ y) :
      J.tube ((FlowCategory.toCube F).map f) (κ f) = I.immersion f :=
    (J.tube_congr _ fun k hk hk' => if_pos ⟨hk, hk'⟩).trans (hI f).symm
  -- the numbers are unique
  have huniq ⦃x y : FlowCategory F⦄ (f : x ⟶ y) (a : (Σ i : Fin N, Fin (d i)) → ℝ)
      (ha : ∀ k, |a k| ≤ T.radius) (ha₀ : ∀ k, ¬ (y.level b ≤ k.1 ∧ k.1 < x.level b) → a k = 0)
      (haI : J.tube ((FlowCategory.toCube F).map f) a = I.immersion f) : κ f = a := by
    funext k
    by_cases hk : y.level b ≤ k.1 ∧ k.1 < x.level b
    · exact (T.tube_injective _ _ _ _ rfl rfl (hk.1.trans_lt hk.2) (fun k => (hκ f k).le) ha
        ((hκI f).trans haI.symm)).2 k hk.1 hk.2
    · rw [hκ₀ f k hk, ha₀ k hk]
  refine ⟨⟨κ, fun x y => ?_, hκ₀, fun x y z f h =>
    huniq (f ≫ h) _ (fun k => ?_) (fun k hk => ?_) ?_⟩, hκ,
      FlowFraming.eq_of_forall (fun _ _ f => hκI f) fun _ _ f => (h₀ f).symm⟩
  · refine continuous_of_isClosed_graph (isCompact_univ_pi fun _ => isCompact_Icc)
      (fun f k _ => abs_le.1 (hκ f k).le) ?_
    have h₁ : Continuous fun z : (x ⟶ y) × Set.pi Set.univ fun _ : Σ i : Fin N, Fin (d i) =>
        Set.Icc (-T.radius) T.radius => (z.1, (z.2 : (Σ i : Fin N, Fin (d i)) → ℝ)) := by fun_prop
    have h₂ : IsClosed {z : (x ⟶ y) × ((Σ i : Fin N, Fin (d i)) → ℝ) |
        (∀ k, ¬ (y.level b ≤ k.1 ∧ k.1 < x.level b) → z.2 k = 0) ∧
          J.tube ((FlowCategory.toCube F).map z.1) z.2 = I.immersion z.1} := by
      simp only [Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (by fun_prop)
        (by fun_prop)).inter (isClosed_eq (continuous_tube_toCube J x y)
          ((I.continuous_immersion x y).comp continuous_fst))
    convert h₂.preimage h₁ using 1
    ext z
    refine ⟨fun hz => ?_, fun hz => huniq z.1 z.2 (fun k => abs_le.2 (z.2.2 k trivial)) hz.1 hz.2⟩
    change κ z.1 = z.2 at hz
    exact ⟨fun k hk => (congrFun hz k).symm.trans (hκ₀ _ k hk),
      (congrArg _ hz.symm).trans (hκI z.1)⟩
  · by_cases hk : y.level b ≤ k.1
    · rw [Pi.add_apply, hκ₀ h k fun h' => h'.2.not_ge hk, add_zero]
      exact (hκ f k).le
    · rw [Pi.add_apply, hκ₀ f k fun h' => hk h'.1, zero_add]
      exact (hκ h k).le
  · rw [Pi.add_apply, hκ₀ f k fun h' => hk ⟨(I.level_le_of_hom h).trans h'.1, h'.2⟩,
      hκ₀ h k fun h' => hk ⟨h'.1, h'.2.trans_le (I.level_le_of_hom f)⟩, add_zero]
  · rw [Functor.map_comp, tube_comp_add J _ _ (hκ₀ f) (hκ₀ h), hκI, hκI, I.immersion_comp]

/-- **From the pull-back to a framing over the cube.** A framing of the flow category of a diagram
whose points lie in the tubes of a framing of the cube flow category, with the frame of the cube,
is the end of a tubular family that starts at the pull-back. -/
theorem exists_isTubular_pullback {I : FlowFraming (FlowCategory F) (FlowCategory.level b) d}
    (h : ∀ ⦃x y : FlowCategory F⦄ (f : x ⟶ y),
      I.frame f = J.frame ((FlowCategory.toCube F).map f) ∧ ∃ c : (Σ i : Fin N, Fin (d i)) → ℝ,
        (∀ k, |c k| < T.radius) ∧ I.immersion f = J.tube ((FlowCategory.toCube F).map f) c) :
    ∃ H : unitInterval → FlowFraming (FlowCategory F) (FlowCategory.level b) d,
      IsTubular H ∧ H 0 = J.pullback F ∧ H 1 = I := by
  obtain ⟨κ, hκ, rfl⟩ := exists_displace_eq T h
  refine ⟨_, isTubular_displace T hκ, FlowFraming.eq_of_forall (fun x y f => ?_) fun _ _ _ => rfl,
    FlowFraming.eq_of_forall (fun x y f => ?_) fun _ _ _ => rfl⟩
  · change J.tube _ ((0 : ℝ) • κ.shift f) = J.immersion _
    simp [FlowFraming.tube]
  · change J.tube _ ((1 : ℝ) • κ.shift f) = J.tube _ (κ.shift f)
    rw [one_smul]

end Displace

end StatementNotions.KhovanovFlow
