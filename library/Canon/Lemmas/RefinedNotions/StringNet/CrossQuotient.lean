import Canon.Lemmas.BordismPresentation.StringNet.Marked.ClosedEquiv
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Directions

/-!
# Pulling strands across a marked point makes small loops their dimensions

On a closed surface with a cell decomposition that has the marked points among its vertices, the
small loops coloured by an object round a marked point are the values of one operator on the string
nets with marked points, whichever disc round the point they are drawn in. The relation that pulls
strands across the marked points is the same as the relation that these operators are the dimensions
of their colours.

## Main definitions and results

* `RefinedNotions.StringNet.pullRelations`: the relations that pull a strand across a marked point.
* `RefinedNotions.StringNet.exists_markedSpace_equiv`: arcs that are left by the same graphs.
* `RefinedNotions.StringNet.exists_loopOperator`: the operator of the small loops round a marked point.
* `RefinedNotions.StringNet.exists_pullRelations_eq_span`: the two relations agree.
* `RefinedNotions.StringNet.map_span_eq_pullRelations`: the relations of small loops on another space
  that is mapped onto the string nets with marked points.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory TensorCat Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets
open _root_.StringNet (extendedSpace extendedMk extendedLoops loopAt discSource boundaryWord)
open scoped Manifold

universe w s v u t a x

section Relations

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  (σ : SurfaceOrientation S) {A : Type a} (P : Set S) (v : A → ℝ → S) (Y : A → Center C)

/-- The relations that pull a strand across a marked point (Figure 18). -/
noncomputable abbrev pullRelations : Submodule k (MarkedSpace k σ P v fun a => (Y a).1) :=
  Submodule.span k {x | ∃ (a : A) (G G' : MarkedGraph σ P v fun a => (Y a).1),
    IsPullAcross σ P (Y a) (v a 0) G.1.toGraphData G'.1.toGraphData ∧
      x = markedMk k G - markedMk k G'}

variable {k σ P v}

/-- **Arcs that are left by the same graphs have the same string nets** with marked points. -/
theorem exists_markedSpace_equiv {A' : Type*} {v' : A' → ℝ → S} {V : A → C} {V' : A' → C}
    (h : ∀ G : ColouredGraph C σ univ,
      IsMarkedGraph P v V G.toGraphData ↔ IsMarkedGraph P v' V' G.toGraphData) :
    ∃ J : MarkedSpace k σ P v V ≃ₗ[k] MarkedSpace k σ P v' V',
      ∀ (G : MarkedGraph σ P v V) (G' : MarkedGraph σ P v' V'), G.1 = G'.1 →
        J (markedMk k G) = markedMk k G' := by
  let e : MarkedGraph σ P v V ≃ MarkedGraph σ P v' V' := Equiv.subtypeEquivRight h
  have he : (markedNull k σ P v V).map (Finsupp.domLCongr e (R := k) (M := k)).toLinearMap =
      markedNull k σ P v' V' := by
    rw [markedNull, markedNull, Submodule.map_span]
    congr 1
    ext c
    constructor
    · rintro ⟨_, ⟨n, x, G, L, g, y, hd, hy, ha, h0, rfl⟩, rfl⟩
      exact ⟨n, x, fun i => e (G i), L, g, y, hd, hy, ha, h0, by simp [map_sum]⟩
    · rintro ⟨n, x, G, L, g, y, hd, hy, ha, h0, rfl⟩
      exact ⟨_, ⟨n, x, fun i => e.symm (G i), L, g, y, hd, hy, ha, h0, rfl⟩, by simp [map_sum]⟩
  refine ⟨Submodule.Quotient.equiv _ _ (Finsupp.domLCongr e) he, fun G G' hG => ?_⟩
  obtain rfl : e G = G' := Subtype.ext hG
  rw [markedMk, markedMk, Submodule.mkQ_apply, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_coe, Finsupp.domLCongr_single, Submodule.mkQ_apply]

end Relations

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  (Δ : CellDecomposition σ M base)

/-- **The small loops round a marked point are the values of one operator**, whichever disc round
the point they are drawn in. -/
theorem exists_loopOperator
    (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
    (hC : IsUnitCentral C) (f : {f | (Y f).isSome}) (A : C) :
    ∃ T : Module.End k (MarkedSpace k σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0)
        (markedArc Δ) fun f => ((Y f).get f.2).1),
      ∀ (h : ℂ → S) (time place : D → ℝ) (τ q : ℝ), IsLegSquare Δ f h time place τ q →
        ∀ G, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ L : MarkedGraph σ _ (markedArc Δ)
          fun f : {f | (Y f).isSome} => ((Y f).get f.2).1,
            IsCrossLoop h τ r ((Y f).get f.2) A G.1.toGraphData L.1.toGraphData →
              markedMk k L = T (markedMk k G) := by
  classical
  obtain ⟨o⟩ : Nonempty (_root_.StringNet.Orientation M) := by
    choose rep hrep using M.edge_surjective
    refine ⟨fun x => decide (rep (M.edge x) = x), fun x => ?_⟩
    beta_reduce
    rw [← (M.edge_eq_iff x (M.flip x)).2 (.inr rfl)]
    rcases (M.edge_eq_iff x (rep (M.edge x))).1 (hrep _).symm with h | h
    · simp [h, (M.flip_ne x).symm]
    · simp [h, M.flip_ne x]
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hQ := finite_range Δ.point
  set P := range fun f : {f | (Y f).isSome} => markedArc Δ f 0 with hPdef
  have hPQ : P ⊆ range Δ.point := by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, (markedArc_zero Δ f).symm⟩
  have hP := hQ.subset hPQ
  have hv : ∀ f : {f | (Y f).isSome}, markedArc Δ f 0 ∈ P := mem_range_self
  have hvQ : ∀ f : {f | (Y f).isSome}, markedArc Δ f 0 ∈ range Δ.point := fun f => hPQ (hv f)
  have hR := markedRealise_bijective (o := o) (k := k) (Δ := Δ) hΦ hC
  set R := markedRealise (o := o) k Δ hΦ with hRdef
  set I := markedInclusion k σ (markedArc Δ) (discColour Y) hPQ with hIdef
  have hI : Function.Surjective I := markedInclusion_surjective hQ hPQ hv
  let e := LinearEquiv.ofBijective R hR
  let B := I ∘ₗ R ∘ₗ extendedLoops k M o base.1 Y (loopAt (M.vert (base.1 f)) A) ∘ₗ
    e.symm.toLinearMap
  have hB : ∀ x, B (R x) = I (R (extendedLoops k M o base.1 Y (loopAt (M.vert (base.1 f)) A) x)) :=
    fun x => congrArg (fun y => I (R (extendedLoops k M o base.1 Y _ y))) (e.symm_apply_apply x)
  -- the dual graphs
  let G : (X : E → C) → (∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f) →
      MarkedGraph σ (range Δ.point) (markedArc Δ) (discColour Y) := fun X ψ =>
    ⟨(markedDualGraph Δ o X (discColour Y) (centreColour ψ) hΦ).ofSubset (subset_univ _),
      isMarkedGraph_markedDualData Δ o X _ _⟩
  have hG : ∀ X ψ, R (extendedMk k M o base.1 Y X ψ) = markedMk k (G X ψ) := fun X ψ =>
    markedRealise_mk Δ hΦ X ψ
  have hspan := _root_.StringNet.span_range_extendedMk (k := k) (M := M) (o := o) (base := base.1)
    (Y := Y)
  obtain ⟨T, hT⟩ := exists_comp_markedInclusion hC hQ hPQ hv B (by
    rintro _ ⟨⟨p, rfl⟩, hp⟩ i H
    have hpf : ∀ f : {f | (Y f).isSome}, M.vert (base.1 f) ≠ p := fun f hf =>
      hp ⟨f, (markedArc_zero Δ f).trans (congrArg _ hf)⟩
    obtain ⟨φ, hφ⟩ := (isLocalIn_roundValue (isLocalIn_markedClass (k := k) (V := discColour Y)
      hQ hvQ) hC isOpen_univ hQ (subset_univ _) ⟨p, rfl⟩ i.out).exists_markedMap
      (v := markedArc Δ) (V := discColour Y)
    have key : φ ∘ₗ R = R ∘ₗ extendedLoops k M o base.1 Y (loopAt p i.out) := by
      refine LinearMap.ext_on hspan ?_
      rintro _ ⟨⟨X, ψ⟩, rfl⟩
      show φ (R (extendedMk k M o base.1 Y X ψ)) = _
      rw [hG, hφ]
      exact roundValue_markedDual hΦ hC hpf _ X ψ rfl
    have hφI : ∀ y, I (φ y) = PivotalCategoryB.scalarDim k i.out • I y := fun y => by
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, smul_add, ha, hb]
      | single K a =>
        rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul, smul_comm]
        refine congrArg (a • ·) ?_
        exact (congrArg I (hφ K)).trans (markedInclusion_roundValue hC hQ hPQ hv ⟨⟨p, rfl⟩, hp⟩ _ K)
    obtain ⟨x, hx⟩ := hR.2 (markedMk k H)
    have hcomm := LinearMap.congr_fun (_root_.StringNet.commute_extendedLoops_loopAt k M o base.1 Y
      (hpf f) A i.out).eq x
    simp only [Module.End.mul_apply] at hcomm
    rw [← hφ H, ← hx, hB, ← hφI]
    refine (congrArg B (LinearMap.congr_fun key x)).trans ((hB _).trans ?_)
    rw [hcomm]
    exact (congrArg I (LinearMap.congr_fun key _)).symm)
  have hTI : ∀ y, T (I y) = B y := fun y => LinearMap.congr_fun hT y
  refine ⟨T, fun h time place τ q hh H => ?_⟩
  refine eventually_crossLoop_of_span hP hv hh.disc (hh.centre.trans (markedArc_zero Δ f).symm)
    (fun H => exists_isCrossLoop hP hh.disc (hh.centre.trans (markedArc_zero Δ f).symm)
      hh.leg_place.1 hh.leg_time.choose_spec (fun s hs => hh.leg s ⟨hs.1, by linarith [hs.2]⟩)
      (by simp [discColour]) A H) LinearMap.id T
    (W := range fun X : _root_.StringNet.ExtendedGraph C M o base.1 Y =>
      ⟨(G X.1 X.2).1, (G X.1 X.2).2.mono hPQ⟩) ?_ ?_ H
  · rw [eq_top_iff, ← (LinearMap.range_eq_top (f := I ∘ₗ R)).2 (hI.comp hR.2),
      LinearMap.range_eq_map, ← hspan, Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨⟨X, ψ⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨X, ψ⟩, rfl⟩,
      (markedInclusion_markedMk hPQ (G X ψ)).symm.trans (congrArg I (hG X ψ).symm)⟩
  · rintro _ ⟨⟨X, ψ⟩, rfl⟩
    filter_upwards [exists_isCrossLoop hQ hh.disc (hh.centre.trans (markedArc_zero Δ f).symm)
        hh.leg_place.1 hh.leg_time.choose_spec (fun s hs => hh.leg s ⟨hs.1, by linarith [hs.2]⟩)
        (y := (Y f).get f.2) (by simp [discColour]) A (G X ψ),
      markedMk_crossLoop (k := k) (o := o) hΦ hC hh] with r ⟨L, hL⟩ h2
    refine ⟨⟨L.1, L.2.mono hPQ⟩, hL, ?_⟩
    rw [LinearMap.id_apply, ← markedInclusion_markedMk hPQ L, h2 A X ψ L hL,
      ← markedInclusion_markedMk hPQ (G X ψ), hTI, ← hG, hB]

/-- **Pulling strands across the marked points is the same relation as making the small loops round
them their dimensions.** -/
theorem exists_pullRelations_eq_span
    (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
    (hC : IsUnitCentral C) :
    ∃ T : {f | (Y f).isSome} → C →
        Module.End k (MarkedSpace k σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0)
          (markedArc Δ) fun f => ((Y f).get f.2).1),
      (∀ f A (h : ℂ → S) (time place : D → ℝ) (τ q : ℝ), IsLegSquare Δ f h time place τ q →
        ∀ G, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ L : MarkedGraph σ _ (markedArc Δ)
          fun f : {f | (Y f).isSome} => ((Y f).get f.2).1,
            IsCrossLoop h τ r ((Y f).get f.2) A G.1.toGraphData L.1.toGraphData →
              markedMk k L = T f A (markedMk k G)) ∧
      pullRelations k σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
          (fun f => (Y f).get f.2) =
        Submodule.span k {x | ∃ f A y, x = T f A y - PivotalCategoryB.scalarDim k A • y} := by
  have hP : (range fun f : {f | (Y f).isSome} => markedArc Δ f 0).Finite :=
    have : Finite F := Finite.of_surjective _ M.face_surjective
    finite_range _
  have hv : ∀ f : {f | (Y f).isSome}, markedArc Δ f 0 ∈
      range fun f : {f | (Y f).isSome} => markedArc Δ f 0 := mem_range_self
  choose T hT using exists_loopOperator (k := k) Δ hΦ hC
  refine ⟨T, hT, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨f, G, G', h, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.Quotient.eq]
    refine eq_of_isPullAcross Δ (Submodule.mkQ _) rfl hP hv (fun h time place τ q hh A G => ?_) h
    filter_upwards [hT f A h time place τ q hh G] with r hr L hL
    rw [hr L hL, ← map_smul]
    exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨f, A, _, rfl⟩)
  · rintro _ ⟨f, A, y, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.Quotient.eq]
    set N := pullRelations k σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
      fun f : {f | (Y f).isSome} => (Y f).get f.2
    suffices h : N.mkQ ∘ₗ T f A = PivotalCategoryB.scalarDim k A • N.mkQ from
      LinearMap.congr_fun h y
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_)
    obtain ⟨h, time, place, τ, q, hh, h4⟩ := exists_crossLoop_eq_smul Δ (f := f) N.mkQ
      (fun H H' h => (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨f, H, H', h, rfl⟩))
      hC hP hv A
    obtain ⟨r, ⟨L, hL⟩, h2, h3⟩ := ((exists_isCrossLoop hP hh.disc
      (hh.centre.trans (markedArc_zero Δ f).symm) hh.leg_place.1 hh.leg_time.choose_spec
      (fun s hs => hh.leg s ⟨hs.1, by linarith [hs.2]⟩) rfl A G).and
        ((hT f A h time place τ q hh G).and (h4 G))).exists
    exact (congrArg N.mkQ (h2 L hL)).symm.trans (h3 L hL)

/-- **The relations that pull strands across the marked points come from small loops** under a
linear map `Θ` onto the string nets with marked points. The operators `t` need to be small loops
under `Θ` in one disc round each marked point only, for arbitrarily small radii, and on a spanning
set. -/
theorem map_span_eq_pullRelations {A : Type a} {Φ : Set F} {φ : A → Φ}
    (hφ : Function.Injective fun a => M.vert (base.1 (φ a))) (hC : IsUnitCentral C)
    {h : A → ℂ → S} {τ : A → ℝ}
    (hh : ∀ a, ∃ (time place : D → ℝ) (q : ℝ), IsLegSquare Δ (φ a) (h a) time place (τ a) q)
    {v : A → ℝ → S}
    (hv : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, v a t = h a (AffineMap.lineMap squareCentre (rim (τ a)) t))
    (Y : A → Center C) {X : Type x} [AddCommGroup X] [Module k X] {P : Set S}
    (hP : P = range fun a => h a squareCentre)
    {Θ : X →ₗ[k] MarkedSpace k σ P v fun a => (Y a).1} (hΘ : Function.Surjective Θ)
    {t : A → C → Module.End k X}
    (ht : ∀ a B, ∃ s : Set X, Submodule.span k s = ⊤ ∧ ∀ x ∈ s,
      ∃ G : MarkedGraph σ P v fun a => (Y a).1, Θ x = markedMk k G ∧ ∃ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ L : MarkedGraph σ P v fun a => (Y a).1,
          IsCrossLoop (h a) (τ a) r (Y a) B G.1.toGraphData L.1.toGraphData ∧
            markedMk k L = Θ (t a B x)) :
    (Submodule.span k {z | ∃ a B x, z = t a B x - PivotalCategoryB.scalarDim k B • x}).map Θ =
      pullRelations k σ P v Y := by
  classical
  choose time place q hh using hh
  have hinj : Function.Injective fun a => (φ a : F) := fun a b e =>
    hφ (congrArg (fun f => M.vert (base.1 f)) e)
  -- the colours of the faces
  let Y' : F → Option (Center C) := fun f =>
    if H : ∃ a, (φ a : F) = f then some (Y H.choose) else none
  have hY' : ∀ a, Y' (φ a) = some (Y a) := fun a => by
    have H : ∃ b, (φ b : F) = φ a := ⟨a, rfl⟩
    rw [show Y' (φ a) = some (Y H.choose) from dif_pos H, hinj H.choose_spec]
  let e : A → {f | (Y' f).isSome} := fun a => ⟨φ a, by simp [hY' a]⟩
  have he : Function.Surjective e := by
    rintro ⟨f, hf⟩
    by_cases H : ∃ a, (φ a : F) = f
    · exact ⟨H.choose, Subtype.ext H.choose_spec⟩
    · simp [Y', H] at hf
  have hget : ∀ a, (Y' (e a)).get (e a).2 = Y a := fun a => by simp [e, hY' a]
  have hleg : ∀ a, IsLegSquare Δ (e a) (h a) (time a) (place a) (τ a) (q a) := fun a =>
    ⟨(hh a).toIsVertexSquare, (hh a).leg_time, (hh a).leg_place, (hh a).leg⟩
  -- the arcs
  have harc : ∀ a, SameStart (v a) (markedArc Δ (e a)) := fun a =>
    ⟨1, ⟨one_pos, le_rfl⟩, id, fun t => q a * t,
      ⟨rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _⟩,
      ⟨mul_zero _, fun _ _ _ _ h => mul_lt_mul_of_pos_left h (hleg a).leg_place.1, by fun_prop,
        fun t ht => ⟨mul_nonneg (hleg a).leg_place.1.le ht.1, by
          nlinarith [(hleg a).leg_place.1, (hleg a).leg_place.2, ht.1, ht.2]⟩⟩,
      fun t ht => (hv a t ht).trans ((hleg a).leg t ⟨ht.1, by linarith [ht.2]⟩).symm⟩
  obtain rfl : P = range fun f : {f | (Y' f).isSome} => markedArc Δ f 0 := by
    rw [hP, ← he.range_comp]
    exact congrArg range (funext fun a =>
      (hleg a).centre.trans (markedArc_zero Δ (e a)).symm)
  have hiff : ∀ G : ColouredGraph C σ univ,
      IsMarkedGraph (range fun f : {f | (Y' f).isSome} => markedArc Δ f 0) v (fun a => (Y a).1)
          G.toGraphData ↔
        IsMarkedGraph (range fun f : {f | (Y' f).isSome} => markedArc Δ f 0) (markedArc Δ)
          (fun f : {f | (Y' f).isSome} => ((Y' f).get f.2).1) G.toGraphData := fun G => by
    have h1 : ∀ a, ∃ f : {f | (Y' f).isSome}, SameStart (v a) (markedArc Δ f) ∧
        ((Y' f).get f.2).1 = (Y a).1 := fun a => ⟨e a, harc a, by rw [hget]⟩
    have h2 : ∀ f : {f | (Y' f).isSome}, ∃ a, SameStart (v a) (markedArc Δ f) ∧
        ((Y' f).get f.2).1 = (Y a).1 := fun f => by
      obtain ⟨a, rfl⟩ := he f
      exact ⟨a, harc a, by rw [hget]⟩
    exact ⟨fun H => H.of_sameStart h1 h2, fun H => H.of_sameStart
      (fun f => (h2 f).imp fun a h => ⟨h.1.symm, h.2.symm⟩)
      fun a => (h1 a).imp fun f h => ⟨h.1.symm, h.2.symm⟩⟩
  obtain ⟨J, hJ⟩ := exists_markedSpace_equiv (k := k) hiff
  obtain ⟨T, hT, hTN⟩ := exists_pullRelations_eq_span (k := k) (Y := Y') Δ
    (fun f g h => by
      obtain ⟨a, rfl⟩ := he f
      obtain ⟨b, rfl⟩ := he g
      exact congrArg e (hφ h)) hC
  have key : ∀ a B x, J (Θ (t a B x)) = T (e a) B (J (Θ x)) := fun a B x => by
    obtain ⟨s, hs, hsG⟩ := ht a B
    refine LinearMap.congr_fun (f := J.toLinearMap ∘ₗ Θ ∘ₗ t a B)
      (g := T (e a) B ∘ₗ J.toLinearMap ∘ₗ Θ) (LinearMap.ext_on hs fun x hx => ?_) x
    obtain ⟨G, hG, hL⟩ := hsG x hx
    obtain ⟨r, ⟨L, hL, hL'⟩, h2⟩ := (hL.and_eventually
      (hT (e a) B (h a) (time a) (place a) (τ a) (q a) (hleg a) ⟨G.1, (hiff _).1 G.2⟩)).exists
    rw [hget] at h2
    show J (Θ (t a B x)) = T (e a) B (J (Θ x))
    rw [← hL', hG, hJ L ⟨L.1, (hiff _).1 L.2⟩ rfl, hJ G ⟨G.1, (hiff _).1 G.2⟩ rfl]
    exact h2 _ hL
  apply Submodule.map_injective_of_injective (f := J.toLinearMap) J.injective
  have h1 : (pullRelations k σ (range fun f : {f | (Y' f).isSome} => markedArc Δ f 0) v Y).map
      J.toLinearMap = pullRelations k σ (range fun f : {f | (Y' f).isSome} => markedArc Δ f 0)
        (markedArc Δ) fun f => (Y' f).get f.2 := by
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨a, G, G', hG, rfl⟩, rfl⟩
      refine ⟨e a, ⟨G.1, (hiff _).1 G.2⟩, ⟨G'.1, (hiff _).1 G'.2⟩, ?_, ?_⟩
      · rw [← (harc a).zero, ← hget a] at hG
        exact hG
      · exact (map_sub J _ _).trans (congrArg₂ _ (hJ G ⟨G.1, (hiff _).1 G.2⟩ rfl)
          (hJ G' ⟨G'.1, (hiff _).1 G'.2⟩ rfl))
    · rintro ⟨f, G, G', hG, rfl⟩
      obtain ⟨a, rfl⟩ := he f
      refine ⟨_, ⟨a, ⟨G.1, (hiff _).2 G.2⟩, ⟨G'.1, (hiff _).2 G'.2⟩, ?_, rfl⟩, ?_⟩
      · rw [← (harc a).zero, ← hget a]
        exact hG
      · exact (map_sub J _ _).trans (congrArg₂ _ (hJ ⟨G.1, (hiff _).2 G.2⟩ G rfl)
          (hJ ⟨G'.1, (hiff _).2 G'.2⟩ G' rfl))
  rw [h1, hTN, Submodule.map_span, Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨a, B, x, rfl⟩, rfl⟩, rfl⟩
    exact ⟨e a, B, J (Θ x), by
      rw [map_sub, map_smul, LinearEquiv.coe_coe, map_sub, map_smul, key]⟩
  · rintro ⟨f, B, y, rfl⟩
    obtain ⟨a, rfl⟩ := he f
    obtain ⟨y, rfl⟩ := J.surjective y
    obtain ⟨x, rfl⟩ := hΘ y
    exact ⟨_, ⟨_, ⟨a, B, x, rfl⟩, rfl⟩, by
      rw [map_sub, map_smul, LinearEquiv.coe_coe, map_sub, map_smul, key]⟩

end RefinedNotions.StringNet
