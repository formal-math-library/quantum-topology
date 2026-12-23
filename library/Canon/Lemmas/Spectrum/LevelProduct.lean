import Canon.AlgebraicTopology.Spectrum.Basic
import Canon.Lemmas.Spectrum.SphereStem
import Canon.Topology.Category.CompactlyGenerated.Diagonal

/-!
# Finite products of the levels of a spectrum

Products of compactly generated spaces need not be compactly generated. Finite products of the
levels of a spectrum are: in a higher level `X(W)` the loops of the dimensions `d₁, …, dₙ` lie side
by side in one cube, so that `X(V₁) × ⋯ × X(Vₙ)` is a closed subspace of one more level.

## Main results

* `CoordinateFree.Spectrum.uCompactlyGeneratedSpace_pi`: the statement.
-/

universe u v w

open CategoryTheory OnePoint Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CoordinateFree.LevelProduct

/-- A subspace of a compactly generated space is compactly generated if its preimages in compact
Hausdorff spaces are closed. -/
theorem uCompactlyGeneratedSpace_of_isEmbedding {P : Type u} {Z : Type v} [TopologicalSpace P]
    [TopologicalSpace Z] [UCompactlyGeneratedSpace.{w} Z] {f : P → Z} (hf : IsEmbedding f)
    (h : ∀ (K : CompHaus.{w}) (g : C(K, Z)), IsClosed (g ⁻¹' range f)) :
    UCompactlyGeneratedSpace.{w} P := by
  refine uCompactlyGeneratedSpace_of_isClosed fun s hs => ?_
  suffices IsClosed (f '' s) by
    rw [← hf.injective.preimage_image s]
    exact this.preimage hf.continuous
  refine UCompactlyGeneratedSpace.isClosed fun K g => ?_
  have hC := h K g
  have : CompactSpace ↥(g ⁻¹' range f) := isCompact_iff_compactSpace.1 hC.isCompact
  choose r hr using fun k : ↥(g ⁻¹' range f) => k.2
  have hrc : Continuous r := hf.continuous_iff.2 <| by
    rw [show f ∘ r = fun k => g k.1 from funext hr]
    exact g.continuous.comp continuous_subtype_val
  have h' := hC.isClosedEmbedding_subtypeVal.isClosedMap _ (hs (CompHaus.of _) ⟨r, hrc⟩)
  convert h' using 1
  ext k
  refine ⟨fun ⟨p, hp, hk⟩ => ⟨⟨k, p, hk⟩, ?_, rfl⟩, ?_⟩
  · change r ⟨k, p, hk⟩ ∈ s
    rwa [hf.injective ((hr ⟨k, p, hk⟩).trans hk.symm)]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨r k, hk, hr k⟩

section Maps

variable {ι : Type*} {K : ι → Type*} [∀ i, TopologicalSpace (K i)] {L : Type*} [TopologicalSpace L]
  {Y : Type v} [TopologicalSpace Y] {q : ∀ i, K i} {l : L} {y : Y} (p : ∀ i, C(L, K i))

/-- The points of `L` that all maps but the `i`-th send to the base point. -/
def part (q : ∀ i, K i) (p : ∀ i, C(L, K i)) (i : ι) : Set L := {x | ∀ j, j ≠ i → p j x = q j}

open Classical in
/-- Based maps `Kᵢ → Y`, side by side on `L`. -/
def join (φ : ∀ i, ContinuousMap.BasedMap (q i) y) (x : L) : Y :=
  if h : ∃ i, p i x ≠ q i then (φ h.choose).1 (p h.choose x) else y

theorem join_of_mem {i : ι} {x : L} (hx : x ∈ part q p i)
    (φ : ∀ i, ContinuousMap.BasedMap (q i) y) : join p φ x = (φ i).1 (p i x) := by
  unfold join
  split_ifs with h
  · have e : h.choose = i := by
      by_contra hne
      exact h.choose_spec (hx _ hne)
    rw [e]
  · push Not at h
    rw [h i, (φ i).2]

theorem join_of_forall {x : L} (hx : ∀ i, p i x = q i)
    (φ : ∀ i, ContinuousMap.BasedMap (q i) y) : join p φ x = y :=
  dif_neg fun ⟨i, hi⟩ => hi (hx i)

theorem isClosed_part [∀ i, T2Space (K i)] (i : ι) : IsClosed (part q p i) := by
  simp only [part, ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (p j).continuous

variable [Finite ι] [∀ i, CompactSpace (K i)] [∀ i, T2Space (K i)]
  (hd : ∀ x i j, i ≠ j → p i x = q i ∨ p j x = q j)

include hd

theorem continuous_join : Continuous fun z : (∀ i, ContinuousMap.BasedMap (q i) y) × L =>
    join p z.1 z.2 := by
  let S : Option ι → Set ((∀ i, ContinuousMap.BasedMap (q i) y) × L) := fun o =>
    o.elim {z | ∀ i, p i z.2 = q i} fun i => {z | z.2 ∈ part q p i}
  refine (locallyFinite_of_finite S).continuous (eq_univ_of_forall fun z => ?_) ?_ ?_
  · by_cases h : ∃ i, p i z.2 ≠ q i
    · obtain ⟨i, hi⟩ := h
      exact mem_iUnion.2 ⟨.some i, fun j hj => (hd z.2 j i hj).resolve_right hi⟩
    · push Not at h
      exact mem_iUnion.2 ⟨.none, h⟩
  · rintro (_ | i)
    · change IsClosed {z : (∀ i, ContinuousMap.BasedMap (q i) y) × L | ∀ i, p i z.2 = q i}
      rw [ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_singleton.preimage ((p i).continuous.comp continuous_snd)
    · exact (isClosed_part p i).preimage continuous_snd
  · rintro (_ | i)
    · exact continuousOn_const.congr fun z hz => join_of_forall p hz z.1
    · refine ContinuousOn.congr (Continuous.continuousOn ?_) fun z hz => join_of_mem p hz z.1
      exact continuous_eval.comp ((continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_fst)).prodMk ((p i).continuous.comp continuous_snd))

/-- Let `pᵢ : L → Kᵢ` be based surjections of compact spaces of which at each point at most one is
off the base point. If the space of based maps `L → Y` is compactly generated, the product of the
spaces of based maps `Kᵢ → Y` is. -/
theorem uCompactlyGeneratedSpace_pi_basedMap [CompactSpace L] [WeakHausdorffSpace.{v} Y]
    [UCompactlyGeneratedSpace.{v} (ContinuousMap.BasedMap l y)] (hp : ∀ i, p i l = q i)
    (hs : ∀ i, Function.Surjective (p i)) :
    UCompactlyGeneratedSpace.{v} (∀ i, ContinuousMap.BasedMap (q i) y) := by
  let Φ : (∀ i, ContinuousMap.BasedMap (q i) y) → ContinuousMap.BasedMap l y := fun φ =>
    ⟨⟨join p φ, (continuous_join p hd).comp (Continuous.prodMk_right φ)⟩, join_of_forall p hp φ⟩
  have hΦ : Continuous Φ :=
    (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_join p hd)).subtype_mk _
  have hsurj (i : ι) (z : K i) : ∃ x ∈ part q p i, p i x = z := by
    obtain ⟨x, rfl⟩ := hs i z
    by_cases h : p i x = q i
    · exact ⟨l, fun j _ => hp j, (hp i).trans h.symm⟩
    · exact ⟨x, fun j hj => (hd x j i hj).resolve_right h, rfl⟩
  have hinj : Function.Injective Φ := fun φ ψ h => funext fun i =>
    Subtype.ext <| ContinuousMap.ext fun z => by
      obtain ⟨x, hx, rfl⟩ := hsurj i z
      exact (join_of_mem p hx φ).symm.trans ((congrArg (fun f : ContinuousMap.BasedMap l y => f.1 x)
        h).trans (join_of_mem p hx ψ))
  have hind : IsInducing Φ := isInducing_iff_nhds.2 fun φ => by
    refine le_antisymm hΦ.continuousAt.le_comap (Filter.tendsto_id'.1 ?_)
    refine tendsto_pi_nhds.2 fun i => IsInducing.subtypeVal.tendsto_nhds_iff.2 <|
      ContinuousMap.tendsto_nhds_compactOpen.2 fun C hC U hU hCU => ?_
    have hc : IsCompact (p i ⁻¹' C ∩ part q p i) :=
      ((hC.isClosed.preimage (p i).continuous).inter (isClosed_part p i)).isCompact
    have ho := (ContinuousMap.isOpen_setOfPred_mapsTo hc hU).preimage
      (continuous_subtype_val (p := fun f : C(L, Y) => f l = y))
    refine Filter.mem_of_superset (Filter.preimage_mem_comap
      (ho.mem_nhds (x := Φ φ) fun x hx => ?_)) fun ψ hψ z hz => ?_
    · change join p φ x ∈ U
      rw [join_of_mem p hx.2 φ]
      exact hCU hx.1
    · obtain ⟨x, hx, rfl⟩ := hsurj i z
      exact join_of_mem p hx ψ ▸ hψ ⟨hz, hx⟩
  refine uCompactlyGeneratedSpace_of_isEmbedding ⟨hind, hinj⟩ fun C g => ?_
  have e : range Φ = {f | (∀ x, (∀ i, p i x = q i) → f.1 x = y) ∧
      ∀ i, ∀ x ∈ part q p i, ∀ x' ∈ part q p i, p i x = p i x' → f.1 x = f.1 x'} := by
    refine subset_antisymm ?_ fun f ⟨hf, hf'⟩ => ?_
    · rintro _ ⟨φ, rfl⟩
      exact ⟨fun x hx => join_of_forall p hx φ, fun i x hx x' hx' h =>
        (join_of_mem p hx φ).trans ((congrArg (φ i).1 h).trans (join_of_mem p hx' φ).symm)⟩
    · have hQ (i : ι) : IsQuotientMap ((p i).restrict (part q p i)) :=
        have := isCompact_iff_compactSpace.1 (isClosed_part p i (q := q)).isCompact
        ((p i).restrict (part q p i)).continuous.isClosedMap.isQuotientMap
          ((p i).restrict (part q p i)).continuous fun z =>
            let ⟨x, hx, h⟩ := hsurj i z
            ⟨⟨x, hx⟩, h⟩
      have hfac (i : ι) : Function.FactorsThrough (f.1.restrict (part q p i))
          ((p i).restrict (part q p i)) := fun x x' h => hf' i x.1 x.2 x'.1 x'.2 h
      let φ (i : ι) : C(K i, Y) := (hQ i).lift (f.1.restrict (part q p i)) (hfac i)
      have hφ (i : ι) {x : L} (hx : x ∈ part q p i) : φ i (p i x) = f.1 x :=
        congrArg (fun g : C(part q p i, Y) => g ⟨x, hx⟩) ((hQ i).lift_comp _ (hfac i))
      let ψ (i : ι) : ContinuousMap.BasedMap (q i) y :=
        ⟨φ i, by rw [← hp i, hφ i fun j _ => hp j, f.2]⟩
      refine ⟨ψ, Subtype.ext <| ContinuousMap.ext fun x => ?_⟩
      by_cases h : ∃ i, p i x ≠ q i
      · obtain ⟨i, hi⟩ := h
        have hx : x ∈ part q p i := fun j hj => (hd x j i hj).resolve_right hi
        exact (join_of_mem p hx ψ).trans (hφ i hx)
      · push Not at h
        exact (join_of_forall p h ψ).trans (hf x h).symm
  have hev (x : L) : Continuous fun c => (g c).1 x :=
    (continuous_eval_const x).comp (continuous_subtype_val.comp g.continuous)
  rw [e]
  simp only [ofPred_and, ofPred_forall, preimage_inter, preimage_iInter, preimage_ofPred_eq]
  exact (isClosed_iInter fun x => isClosed_iInter fun _ =>
      KTop.isClosed_eq_of_wh C ⟨_, hev x⟩ (.const _ y)).inter <|
    isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iInter fun x' => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        KTop.isClosed_eq_of_wh C ⟨_, hev x⟩ ⟨_, hev x'⟩

end Maps

section Cubes

variable (n : ℕ) {M : ℕ}

/-- The nearest point of the unit interval. -/
def clamp : ℝ → I := projIcc 0 1 zero_le_one

theorem continuous_clamp : Continuous clamp := continuous_projIcc

theorem clamp_of_nonpos {a : ℝ} (h : a ≤ 0) : clamp a = 0 := projIcc_of_le_left _ h

theorem clamp_of_one_le {a : ℝ} (h : 1 ≤ a) : clamp a = 1 := projIcc_of_right_le _ h

theorem clamp_coe (a : I) : clamp a = a := projIcc_val _ a

/-- The first coordinate is stretched from the `i`-th of `n` parts of the unit interval. -/
def stretch (i : Fin n) (x : Fin (M + 1) → I) : Fin (M + 1) → I :=
  Fin.cons (clamp (n * x 0 - i)) fun j => x j.succ

/-- The distance of a point of the cube from the boundary. -/
def depth (x : Fin (M + 1) → I) : ℝ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ fun j => min (x j : ℝ) (1 - x j)

/-- A map from the `i`-th of `n` slices of a cube onto a cube of smaller dimension. It sends the
boundary and the other slices to the boundary. -/
def slice {m : ℕ} (hm : m ≤ M) (i : Fin n) (x : Fin (M + 1) → I) : Fin (m + 1) → I :=
  Fin.cons (clamp (4 * depth (stretch n i x))) fun j => clamp (2 * x (j.castLE hm).succ - 1 / 2)

theorem continuous_depth : Continuous (depth (M := M)) := by
  unfold depth
  exact Continuous.finset_inf'_apply _ fun j _ => by fun_prop

theorem continuous_stretch (i : Fin n) : Continuous (stretch (M := M) n i) := by
  unfold stretch
  refine continuous_pi fun j => ?_
  induction j using Fin.cases with
  | zero => exact continuous_clamp.comp (by fun_prop)
  | succ j => exact continuous_apply _

theorem continuous_slice {m : ℕ} (hm : m ≤ M) (i : Fin n) : Continuous (slice n hm i) := by
  unfold slice
  refine continuous_pi fun j => ?_
  induction j using Fin.cases with
  | zero =>
    exact continuous_clamp.comp ((continuous_depth.comp (continuous_stretch n i)).const_mul 4)
  | succ j => exact continuous_clamp.comp (by fun_prop)

theorem depth_nonpos {x : Fin (M + 1) → I} (h : x ∈ Cube.boundary (Fin (M + 1))) : depth x ≤ 0 := by
  obtain ⟨j, hj | hj⟩ := h
  · exact (Finset.inf'_le _ (Finset.mem_univ j)).trans ((min_le_left _ _).trans (by simp [hj]))
  · exact (Finset.inf'_le _ (Finset.mem_univ j)).trans ((min_le_right _ _).trans (by simp [hj]))

theorem slice_mem_boundary {m : ℕ} (hm : m ≤ M) {i : Fin n} {x : Fin (M + 1) → I}
    (h : stretch n i x ∈ Cube.boundary (Fin (M + 1))) :
    slice n hm i x ∈ Cube.boundary (Fin (m + 1)) :=
  ⟨0, .inl (clamp_of_nonpos (by have := depth_nonpos h; linarith))⟩

theorem stretch_mem_boundary {i : Fin n} {x : Fin (M + 1) → I}
    (h : x ∈ Cube.boundary (Fin (M + 1))) : stretch n i x ∈ Cube.boundary (Fin (M + 1)) := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  induction j using Fin.cases with
  | succ j => exact hj
  | zero =>
    refine hj.imp (fun h => clamp_of_nonpos ?_) fun h => clamp_of_one_le ?_
    · simp [h]
    · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      rw [h]
      simp only [Icc.coe_one]
      linarith

theorem stretch_mem_boundary_or {i j : Fin n} (hij : i ≠ j) (x : Fin (M + 1) → I) :
    stretch n i x ∈ Cube.boundary (Fin (M + 1)) ∨ stretch n j x ∈ Cube.boundary (Fin (M + 1)) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)).symm
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  obtain hx | hx := le_total ((n : ℝ) * x 0 - i) 1
  · exact .inr ⟨0, .inl (clamp_of_nonpos (by linarith))⟩
  · exact .inl ⟨0, .inr (clamp_of_one_le hx)⟩

theorem surjective_slice {m : ℕ} (hm : m ≤ M) (i : Fin n) : Function.Surjective (slice n hm i) := by
  intro a
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have ha (j : Fin (m + 1)) : 0 ≤ (a j : ℝ) ∧ (a j : ℝ) ≤ 1 := (a j).2
  have ha₀ : 0 ≤ (a 0 : ℝ) / 4 := div_nonneg (ha 0).1 (by norm_num)
  let x₀ : I := ⟨(i + a 0 / 4) / n, by positivity, by
    have := ha 0
    rw [div_le_one hn]
    linarith⟩
  let r (j : Fin M) : I := if h : (j : ℕ) < m then a (Fin.succ ⟨j, h⟩) else 0
  let x : Fin (M + 1) → I := Fin.cons x₀ fun j => ⟨(r j + 1 / 2) / 2, by
    have := (r j).2.1
    positivity, by
    have := (r j).2.2
    linarith⟩
  have hx₀ : (stretch n i x 0 : ℝ) = a 0 / 4 := by
    have e : (n : ℝ) * x₀ - i = (⟨a 0 / 4, ha₀, by have := ha 0; linarith⟩ : I) := by
      change (n : ℝ) * ((i + a 0 / 4) / n) - i = a 0 / 4
      field_simp
      ring
    change (clamp (n * x₀ - i) : ℝ) = _
    rw [e, clamp_coe]
  have hd : depth (stretch n i x) = a 0 / 4 := by
    have := ha 0
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans
      ((min_le_left _ _).trans hx₀.le)) (Finset.le_inf' _ _ fun j _ => ?_)
    induction j using Fin.cases with
    | zero =>
      rw [hx₀]
      exact le_min le_rfl (by linarith)
    | succ j =>
      have := (r j).2.1
      have := (r j).2.2
      change (a 0 : ℝ) / 4 ≤ min ((r j + 1 / 2) / 2 : ℝ) (1 - (r j + 1 / 2) / 2)
      exact le_min (by linarith) (by linarith)
  refine ⟨x, funext fun j => ?_⟩
  induction j using Fin.cases with
  | zero =>
    change clamp (4 * depth (stretch n i x)) = a 0
    rw [hd, mul_div_cancel₀ _ four_ne_zero, clamp_coe]
  | succ j =>
    change clamp (2 * ((r (j.castLE hm) + 1 / 2) / 2 : ℝ) - 1 / 2) = a j.succ
    have e : r (j.castLE hm) = a j.succ := dif_pos j.2
    rw [e, mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, clamp_coe]

end Cubes

open Module

/-- A sphere maps onto finitely many spheres of smaller dimensions, such that each point goes to the
base point of all but one of them. -/
theorem exists_disjoint_maps {n : ℕ} {E : Fin n → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hE : ∀ i, 0 < finrank ℝ (E i))
    (hF : ∀ i, finrank ℝ (E i) ≤ finrank ℝ F) (hF₀ : 0 < finrank ℝ F) :
    ∃ p : ∀ i, C(OnePoint F, OnePoint (E i)), (∀ i, p i ∞ = ∞) ∧
      (∀ i, Function.Surjective (p i)) ∧ ∀ x i j, i ≠ j → p i x = ∞ ∨ p j x = ∞ := by
  obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hF₀.ne'
  choose m hm using fun i => Nat.exists_eq_succ_of_ne_zero (hE i).ne'
  have hmM (i : Fin n) : m i ≤ M := by
    have := hF i
    rw [hM, hm i] at this
    exact Nat.le_of_succ_le_succ this
  obtain ⟨c, hc, -⟩ := GenLoop.exists_isCollapse_onePoint hM
  choose d hd _ using fun i => GenLoop.exists_isCollapse_onePoint (hm i)
  have hb (i : Fin n) {u : Fin (M + 1) → I} (hu : stretch n i u ∈ Cube.boundary (Fin (M + 1))) :
      d i (slice n (hmM i) i u) = ∞ := (d i).2 _ (slice_mem_boundary n (hmM i) hu)
  choose G hG using fun i => hc.exists_eq_comp (x := (∞ : OnePoint (E i))) (Z := Unit)
    ⟨fun z => d i (slice n (hmM i) i z.2),
      (d i).1.continuous.comp ((continuous_slice n (hmM i) i).comp continuous_snd)⟩
    fun _ u hu => hb i (stretch_mem_boundary n hu)
  refine ⟨fun i => (G i).comp ⟨fun x => ((), x), by fun_prop⟩, fun i => ?_,
    fun i z => ?_, fun x i j hij => ?_⟩
  · have h₀ : (fun _ => 0 : Fin (M + 1) → I) ∈ Cube.boundary (Fin (M + 1)) := ⟨0, .inl rfl⟩
    have hc₀ : c (fun _ => 0) = ∞ := c.2 _ h₀
    exact (congrArg (fun x => G i ((), x)) hc₀).symm.trans
      ((hG i () fun _ => 0).trans (hb i (stretch_mem_boundary n h₀)))
  · obtain ⟨a, rfl⟩ := (hd i).surjective z
    obtain ⟨u, rfl⟩ := surjective_slice n (hmM i) i a
    exact ⟨c u, hG i () u⟩
  · obtain ⟨u, rfl⟩ := hc.surjective x
    exact (stretch_mem_boundary_or n hij u).imp (fun h => (hG i () u).trans (hb i h))
      fun h => (hG j () u).trans (hb j h)

end LevelProduct

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

open Module

/-- Over a universe, finite products of the levels of a spectrum are compactly generated if the
levels are compactly generated and weak Hausdorff. -/
instance Spectrum.uCompactlyGeneratedSpace_pi [IsUniverse U]
    (X : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))
    [∀ V, UCompactlyGeneratedSpace.{v} (X.obj.space V)]
    [∀ V, WeakHausdorffSpace.{v} (X.obj.space V)] {n : ℕ}
    (V : Fin n → (IndexingSet.univ : IndexingSet U)) :
    UCompactlyGeneratedSpace.{v} (∀ i, X.obj.space (V i)) := by
  have hV (i : Fin n) : FiniteDimensional ℝ (V i).1 := (V i).2
  let T : (IndexingSet.univ : IndexingSet U) := ⟨⨆ i, (V i).1, Submodule.finiteDimensional_iSup _⟩
  obtain ⟨W, hW⟩ := IndexingSet.exists_lt T
  have : FiniteDimensional ℝ W.1 := W.2
  have hVW (i : Fin n) : (V i).1 < W.1 := (le_iSup (fun i => (V i).1) i).trans_lt hW
  let B : (IndexingSet.univ : IndexingSet U) :=
    ⟨⊥, (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ U))⟩
  have hpos {V : Submodule ℝ U} [FiniteDimensional ℝ V] (h : V < W.1) :
      0 < finrank ℝ ↥(W.1 ⊓ Vᗮ) := by
    refine Nat.pos_of_ne_zero fun h₀ => h.not_ge ?_
    rw [← Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h.le, inf_comm,
      Submodule.finrank_eq_zero.1 h₀, sup_bot_eq]
  obtain ⟨p, hp, hs, hd⟩ := LevelProduct.exists_disjoint_maps (E := fun i => ↥(W.1 ⊓ (V i).1ᗮ))
    (F := ↥(W.1 ⊓ (B.1)ᗮ)) (fun i => hpos (hVW i))
    (fun i => Submodule.finrank_mono (inf_le_inf_left _ (Submodule.orthogonal_le bot_le)))
    (hpos (bot_le.trans_lt hW))
  have hB : UCompactlyGeneratedSpace.{v}
      (ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ B.1ᗮ)) (X.obj.base W)) :=
    LevelProduct.uCompactlyGeneratedSpace_of_isEmbedding
      (X.property B W bot_le).homeomorph.symm.isEmbedding fun K g => by
        rw [(Homeomorph.surjective _).range_eq]
        exact isClosed_univ
  have := LevelProduct.uCompactlyGeneratedSpace_pi_basedMap (y := X.obj.base W) p hd hp hs
  exact LevelProduct.uCompactlyGeneratedSpace_of_isEmbedding
    (Homeomorph.piCongrRight fun i => (X.property (V i) W (hVW i).le).homeomorph).isEmbedding
      fun K g => by
        rw [(Homeomorph.surjective _).range_eq]
        exact isClosed_univ

end CoordinateFree
