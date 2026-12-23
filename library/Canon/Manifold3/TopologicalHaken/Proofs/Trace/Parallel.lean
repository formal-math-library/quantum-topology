/-
The two parallel copies of a collared surface.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Position
import Canon.Manifold3.Incompressible

/-!
# Parallel copies of a collared surface

The two copies at a given height in a collar of a surface are injective on fundamental groups with
the surface, and a homomorphism of the fundamental group of a component of the surface that does
not lift gives one of theirs.

## Main results

* `NormalSurfaces.Haken.HasObstructedHom.of_homotopic_retraction`,
  `NormalSurfaces.Haken.HasObstructedHom.of_retraction`
* `NormalSurfaces.Haken.isPi1Injective_parallel`
* `NormalSurfaces.Haken.connectedComponentIn_parallel`
* `NormalSurfaces.Haken.hasObstructedHom_parallel`
* `NormalSurfaces.Haken.locallyPathConnectedSpace_parallel`
-/

open Set Topology
open Path.Homotopic.Quotient renaming mk → qmk

namespace NormalSurfaces.Haken

/-- An obstruction passes to a space of which the space is a retract up to homotopy. -/
theorem HasObstructedHom.of_homotopic_retraction {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] (h : HasObstructedHom A) (i : C(A, B)) (r : C(B, A))
    (hri : ((r.comp i).Homotopic (ContinuousMap.id A))) : HasObstructedHom B := by
  obtain ⟨C, Q, hC, hQ, hCf, hQf, π, x, χ, hπ, hχ⟩ := h
  obtain ⟨H⟩ := hri
  refine ⟨C, Q, hC, hQ, hCf, hQf, π, i x,
    χ.comp ((FundamentalGroup.fundamentalGroupMulEquivOfPath (H.evalAt x)).toMonoidHom.comp
      (FundamentalGroup.map r (i x))), hπ,
    fun ψ hψ => hχ (ψ.comp (FundamentalGroup.map i x)) (MonoidHom.ext fun l => ?_)⟩
  refine (DFunLike.congr_fun hψ (FundamentalGroup.map i x l)).trans (congrArg χ ?_)
  exact ((congrArg _ (FundamentalGroup.map_comp_apply r i x l).symm).trans
    (FundamentalGroup.map_eq_mulEquivOfPath_evalAt H x l).symm).trans
    (FundamentalGroup.map_id_apply x l)

/-- An obstruction passes to a space of which the space is a retract. -/
theorem HasObstructedHom.of_retraction {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (h : HasObstructedHom A) (i : C(A, B)) (r : C(B, A)) (hri : ∀ a, r (i a) = a) :
    HasObstructedHom B :=
  h.of_homotopic_retraction i r
    (by rw [show r.comp i = ContinuousMap.id A from ContinuousMap.ext hri])

variable {M : Type} [TopologicalSpace M] {S : Set M} {c : S × Ioo (-1 : ℝ) 1 → M}
  (hc : IsOpenEmbedding c) (hc0 : ∀ s : S, c (s, ⟨0, by simp⟩) = s) {t₀ : ℝ}

include hc in
/-- The coordinates of a collar are continuous on sets within it. -/
theorem exists_collarCoordinates {Z : Set M} (hZ : ∀ y ∈ Z, y ∈ range c) :
    ∃ q : C(Z, S × Ioo (-1 : ℝ) 1), ∀ y : Z, c (q y) = y := by
  refine ⟨⟨fun y => hc.isEmbedding.toHomeomorph.symm ⟨y, hZ y y.2⟩,
    hc.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩,
    fun y => ?_⟩
  exact congrArg Subtype.val
    (hc.isEmbedding.toHomeomorph.apply_symm_apply (⟨y, hZ y y.2⟩ : range c))

include hc hc0 in
/-- The parallel copies of an injective surface are injective. -/
theorem isPi1Injective_parallel (hS : Manifold3.IsPi1Injective S) {Z : Set M}
    (hZ : ∀ y, y ∈ Z ↔ ∃ p, |(p.2 : ℝ)| = t₀ ∧ c p = y) : Manifold3.IsPi1Injective Z := by
  obtain ⟨q, hq⟩ := exists_collarCoordinates hc fun y hy =>
    let ⟨p, _, hp⟩ := (hZ y).1 hy
    ⟨p, hp⟩
  have hqh : ∀ y : Z, |((q y).2 : ℝ)| = t₀ := fun y => by
    obtain ⟨p, hp, hpy⟩ := (hZ y).1 y.2
    rw [show q y = p from hc.injective ((hq y).trans hpy.symm)]
    exact hp
  rintro ⟨_, hy⟩
  obtain ⟨⟨s, t⟩, ht, rfl⟩ := (hZ _).1 hy
  let j : C(S, Z) := ⟨fun s' => ⟨c (s', t), (hZ _).2 ⟨(s', t), ht, rfl⟩⟩,
    (hc.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let val : C(Z, M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the copy is homotopic to the surface
  have hmem : ∀ θ : unitInterval, (θ : ℝ) * t ∈ Ioo (-1 : ℝ) 1 := fun θ => by
    have h1 : |(θ : ℝ) * t| < 1 := by
      rw [abs_mul, abs_of_nonneg θ.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) θ.2.2).trans_lt (abs_lt.2 t.2)
    exact ⟨(abs_lt.1 h1).1, (abs_lt.1 h1).2⟩
  let H : ContinuousMap.Homotopy (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) (val.comp j) :=
    { toFun := fun p => c (p.2, ⟨(p.1 : ℝ) * t, hmem p.1⟩)
      continuous_toFun := hc.continuous.comp (continuous_snd.prodMk (Continuous.subtype_mk
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const) _))
      map_zero_left := fun s' => by simpa using hc0 s'
      map_one_left := fun s' => by simp [val, j] }
  have hinj : Function.Injective (FundamentalGroup.map (val.comp j) s) := fun a b hab => by
    rw [FundamentalGroup.map_eq_mulEquivOfPath_evalAt H s a,
      FundamentalGroup.map_eq_mulEquivOfPath_evalAt H s b] at hab
    exact hS s ((FundamentalGroup.fundamentalGroupMulEquivOfPath _).injective hab)
  -- every loop at a point of the copy runs in the copy
  have hsurj : Function.Surjective (FundamentalGroup.map j s) := fun a => by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    have hconst : ∀ θ, ((q (γ θ)).2 : ℝ) = t := fun θ => by
      have h0 : ((q (γ 0)).2 : ℝ) = t := by
        rw [γ.source, show q (j s) = (s, t) from hc.injective (hq (j s))]
      refine (isPreconnected_univ.constant_of_mapsTo (T := {t₀, -t₀})
        (isDiscrete_iff_discreteTopology.2 inferInstance)
        (by fun_prop : Continuous fun θ => ((q (γ θ)).2 : ℝ)).continuousOn
        (fun θ' _ => ?_) (mem_univ θ) (mem_univ 0)).trans h0
      rcases abs_choice ((q (γ θ')).2 : ℝ) with h | h
      · exact Or.inl (h ▸ hqh _)
      · exact Or.inr (mem_singleton_iff.2 (by rw [← hqh (γ θ'), h, neg_neg]))
    let δ : Path s s :=
      { toFun := fun θ => (q (γ θ)).1
        continuous_toFun := by fun_prop
        source' := by rw [γ.source, show q (j s) = (s, t) from hc.injective (hq (j s))]
        target' := by rw [γ.target, show q (j s) = (s, t) from hc.injective (hq (j s))] }
    refine ⟨FundamentalGroup.fromPath (qmk δ), ?_⟩
    rw [show a = FundamentalGroup.fromPath (qmk γ) from hγ.symm]
    change FundamentalGroup.fromPath (qmk (δ.map j.continuous)) = _
    congr 2
    ext θ
    show c ((q (γ θ)).1, t) = γ θ
    rw [← hq (γ θ)]
    exact congrArg (fun u => c ((q (γ θ)).1, u)) (Subtype.ext (hconst θ)).symm
  intro a b hab
  obtain ⟨a, rfl⟩ := hsurj a
  obtain ⟨b, rfl⟩ := hsurj b
  refine congrArg _ (hinj ?_)
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨γ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  exact hab

include hc in
/-- A component of the surface gives a component of a parallel copy, and the other components are
clopen in the copies. -/
theorem connectedComponentIn_parallel (ht₀ : 0 < t₀) {Z : Set M}
    (hZ : ∀ y, y ∈ Z ↔ ∃ p, |(p.2 : ℝ)| = t₀ ∧ c p = y) {t : Ioo (-1 : ℝ) 1}
    (ht : (t : ℝ) = t₀) (z : S) :
    connectedComponentIn Z (c (z, t)) = (fun s => c (s, t)) '' connectedComponent z := by
  have hcont : Continuous fun s : S => c (s, t) :=
    hc.continuous.comp (continuous_id.prodMk continuous_const)
  have hin : ∀ s : S, c (s, t) ∈ Z := fun s =>
    (hZ _).2 ⟨(s, t), by simp [ht, abs_of_pos ht₀], rfl⟩
  refine subset_antisymm (fun y hy => ?_) ((isPreconnected_connectedComponent.image _
    hcont.continuousOn).subset_connectedComponentIn ⟨z, mem_connectedComponent, rfl⟩
      (image_subset_iff.2 fun s _ => hin s))
  set K := connectedComponentIn Z (c (z, t))
  obtain ⟨q, hq⟩ := exists_collarCoordinates hc (Z := K) fun y hy =>
    let ⟨p, _, hp⟩ := (hZ y).1 (connectedComponentIn_subset _ _ hy)
    ⟨p, hp⟩
  have hqh : ∀ y : K, |((q y).2 : ℝ)| = t₀ := fun y => by
    obtain ⟨p, hp, hpy⟩ := (hZ y).1 (connectedComponentIn_subset _ _ y.2)
    rw [show q y = p from hc.injective ((hq y).trans hpy.symm)]
    exact hp
  have : PreconnectedSpace K :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
  let y₀ : K := ⟨c (z, t), mem_connectedComponentIn (hin z)⟩
  have hy₀ : q y₀ = (z, t) := hc.injective (hq y₀)
  have hconst : ((q ⟨y, hy⟩).2 : ℝ) = t := by
    refine (isPreconnected_univ.constant_of_mapsTo (T := {t₀, -t₀})
      (isDiscrete_iff_discreteTopology.2 inferInstance)
      (by fun_prop : Continuous fun y' : K => ((q y').2 : ℝ)).continuousOn
      (fun y' _ => ?_) (mem_univ _) (mem_univ y₀)).trans (by rw [hy₀])
    rcases abs_choice ((q y').2 : ℝ) with h | h
    · exact Or.inl (h ▸ hqh _)
    · exact Or.inr (mem_singleton_iff.2 (by rw [← hqh y', h, neg_neg]))
  refine ⟨(q ⟨y, hy⟩).1, ?_, ?_⟩
  · exact (isPreconnected_range (continuous_fst.comp q.continuous)).subset_connectedComponent
      ⟨y₀, by simp [hy₀]⟩ ⟨_, rfl⟩
  · exact (congrArg (fun u => c ((q ⟨y, hy⟩).1, u)) (Subtype.ext hconst).symm).trans (hq _)

include hc in
/-- An obstruction of a component of a parallel copy is one of the copies. -/
theorem hasObstructedHom_parallel [LocallyConnectedSpace S] (ht₀ : 0 < t₀) {Z : Set M}
    (hZ : ∀ y, y ∈ Z ↔ ∃ p, |(p.2 : ℝ)| = t₀ ∧ c p = y) {t : Ioo (-1 : ℝ) 1}
    (ht : (t : ℝ) = t₀) (z : S)
    (h : HasObstructedHom ↥(connectedComponentIn Z (c (z, t)))) : HasObstructedHom Z := by
  classical
  obtain ⟨q, hq⟩ := exists_collarCoordinates hc fun y hy =>
    let ⟨p, _, hp⟩ := (hZ y).1 hy
    ⟨p, hp⟩
  have hqh : ∀ y : Z, |((q y).2 : ℝ)| = t₀ := fun y => by
    obtain ⟨p, hp, hpy⟩ := (hZ y).1 y.2
    rw [show q y = p from hc.injective ((hq y).trans hpy.symm)]
    exact hp
  set W : Set Z := {y | (q y).1 ∈ connectedComponent z ∧ 0 < ((q y).2 : ℝ)}
  have hW : IsClopen W := by
    refine ⟨?_, (isOpen_connectedComponent.preimage
      (continuous_fst.comp q.continuous)).inter
      (isOpen_lt continuous_const (continuous_subtype_val.comp
        (continuous_snd.comp q.continuous)))⟩
    have e : W = {y | (q y).1 ∈ connectedComponent z ∧ 0 ≤ ((q y).2 : ℝ)} := Set.ext fun y =>
      and_congr_right fun _ => ⟨le_of_lt, fun hle => lt_of_le_of_ne hle fun e => by
        simpa [← e, ht₀.ne] using hqh y⟩
    rw [e]
    exact (isClosed_connectedComponent.preimage (continuous_fst.comp q.continuous)).inter
      (isClosed_le continuous_const (continuous_subtype_val.comp
        (continuous_snd.comp q.continuous)))
  have hin : c (z, t) ∈ Z := (hZ _).2 ⟨(z, t), by simp [ht, abs_of_pos ht₀], rfl⟩
  have hK : ∀ y : Z, y ∈ W ↔ (y : M) ∈ connectedComponentIn Z (c (z, t)) := fun y => by
    rw [connectedComponentIn_parallel hc ht₀ hZ ht z]
    constructor
    · rintro ⟨hz, hpos⟩
      refine ⟨_, hz, (congrArg (fun u => c ((q y).1, u)) (Subtype.ext ?_)).trans (hq y)⟩
      rw [ht, ← hqh y, abs_of_pos hpos]
      rfl
    · rintro ⟨s, hs, hsy⟩
      rw [show W = {y | (q y).1 ∈ connectedComponent z ∧ 0 < ((q y).2 : ℝ)} from rfl, mem_ofPred,
        show q y = (s, t) from hc.injective ((hq y).trans hsy.symm), ht]
      exact ⟨hs, ht₀⟩
  let y₀ : Z := ⟨c (z, t), hin⟩
  have hy₀ : (y₀ : M) ∈ connectedComponentIn Z (c (z, t)) := mem_connectedComponentIn hin
  let r : Z → ↥(connectedComponentIn Z (c (z, t))) := fun y =>
    ⟨W.piecewise id (fun _ => y₀) y, by
      by_cases hy : y ∈ W
      · rw [piecewise_eq_of_mem _ _ _ hy]
        exact (hK y).1 hy
      · rw [piecewise_eq_of_notMem _ _ _ hy]
        exact hy₀⟩
  have hr : Continuous r := (continuous_subtype_val.comp (continuous_piecewise
    (by simp [hW.frontier_eq]) continuousOn_id continuousOn_const)).subtype_mk _
  refine h.of_retraction ⟨inclusion (connectedComponentIn_subset _ _), continuous_inclusion _⟩
    ⟨r, hr⟩ fun y => Subtype.ext ?_
  show ((W.piecewise id (fun _ => y₀) _ : Z) : M) = y
  rw [piecewise_eq_of_mem _ _ _ ((hK _).2 y.2)]
  rfl

include hc in
/-- The parallel copies of a compact locally path connected surface are locally path connected. -/
theorem locallyPathConnectedSpace_parallel [T2Space M] [CompactSpace S]
    [LocallyPathConnectedSpace S] (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) {Z : Set M}
    (hZ : ∀ y, y ∈ Z ↔ ∃ p, |(p.2 : ℝ)| = t₀ ∧ c p = y) : LocallyPathConnectedSpace Z := by
  let t : Ioo (-1 : ℝ) 1 := ⟨t₀, by linarith [ht₀.1], ht₀.2⟩
  let t' : Ioo (-1 : ℝ) 1 := ⟨-t₀, by linarith [ht₀.2], by linarith [ht₀.1]⟩
  let f : S ⊕ S → Z := Sum.elim
    (fun s => ⟨c (s, t), (hZ _).2 ⟨_, abs_of_pos ht₀.1, rfl⟩⟩)
    (fun s => ⟨c (s, t'), (hZ _).2 ⟨_, (abs_neg t₀).trans (abs_of_pos ht₀.1), rfl⟩⟩)
  have hf : Continuous f := ((hc.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk
    _).sumElim ((hc.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _)
  refine (hf.isClosedMap.isQuotientMap hf fun y => ?_).locallyPathConnectedSpace
  obtain ⟨⟨s, u⟩, hu, huy⟩ := (hZ _).1 y.2
  rcases abs_choice (u : ℝ) with h | h
  · refine ⟨.inl s, Subtype.ext (Eq.trans ?_ huy)⟩
    exact congrArg (fun v => c (s, v)) (Subtype.ext (hu.symm.trans h))
  · refine ⟨.inr s, Subtype.ext (Eq.trans ?_ huy)⟩
    exact congrArg (fun v => c (s, v)) (Subtype.ext (by rw [← neg_neg (u : ℝ), ← h, hu]))

end NormalSurfaces.Haken
