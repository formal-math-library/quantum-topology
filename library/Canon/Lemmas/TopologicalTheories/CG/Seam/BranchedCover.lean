/-
Covers of closed four-manifolds branched along flat surfaces.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Lift
import Canon.Lemmas.CassonGordon.Twisted.LiftOrientation
import Canon.Lemmas.CassonGordon.Twisted.ConvexModel
import Canon.Lemmas.CassonGordon.Twisted.Cover
import Canon.Lemmas.Covering.CoveringFactor
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionDeck
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionOrientation
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionManifold

/-!
# Branched covers of two cocycles

On a closed oriented four-manifold let a cocycle with values in a finite group `A` be given, and
off a flat surface a cocycle modulo `L` which is one on small loops at every point of the surface.
The cover of the pair completes to a closed oriented manifold with the action of `A × ℤ/L`, in
which the points over the surface have the second factor as isotropy.

## Main definitions

* `FarTopology.CG.BranchedCover`: the data of such a cover.

## Main results

* `FarTopology.CG.hasFlatChartAt_preimage`: flat surfaces under local homeomorphisms.
* `FarTopology.CG.exists_branchedCover`: existence.
-/

open Set Function Topology AlgebraicTopology SingularSimplex TopManifold CassonGordon
open Knot.CassonGordon

noncomputable section

namespace FarTopology.CG

/-- A flat surface pulls back along a local homeomorphism. -/
theorem hasFlatChartAt_preimage {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {f : X' → X} (hf : IsLocalHomeomorph f) {n k : ℕ} {T : Set X} {x : X'}
    (h : HasFlatChartAt n k T (f x)) : HasFlatChartAt n k (f ⁻¹' T) x := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  obtain ⟨e, he, rfl⟩ := hf x
  refine ⟨e.trans Φ, ⟨he, hx⟩, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y, ⟨hy, hyT⟩, rfl⟩
    exact ⟨(e.trans Φ).map_source hy,
      (hΦ.subset ⟨e y, ⟨hy.2, hyT⟩, rfl⟩).2⟩
  · rintro w ⟨hw, hwP⟩
    refine ⟨(e.trans Φ).symm w, ⟨(e.trans Φ).map_target hw, ?_⟩, (e.trans Φ).right_inv hw⟩
    show e (e.symm (Φ.symm w)) ∈ T
    rw [e.right_inv hw.2]
    obtain ⟨v, ⟨hvs, hvT⟩, hvw⟩ := hΦ.symm.subset ⟨hw.1, hwP⟩
    rw [← hvw, Φ.left_inv hvs]
    exact hvT

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {L : ℕ}

/-- A cover of the complement of `T` of a pair of cocycles, completed to a closed oriented
manifold with the action of `A × ℤ/L`. -/
structure BranchedCover (OX : singularChain X 4 → X → Prop) (T : Set X)
    (aA : singularCochain X A 1) (d : singularCochain ↥Tᶜ (ZMod L) 1) where
  /-- The closed manifold. -/
  Y : Type
  /-- Its topology. -/
  [topY : TopologicalSpace Y]
  /-- It is Hausdorff. -/
  [t2Y : T2Space Y]
  /-- It is compact. -/
  [compactY : CompactSpace Y]
  /-- The action. -/
  [actY : MulAction (Multiplicative (A × ZMod L)) Y]
  /-- The action is by homeomorphisms. -/
  [contY : ContinuousConstSMul (Multiplicative (A × ZMod L)) Y]
  /-- The cover of the complement. -/
  E : Type
  /-- Its topology. -/
  [topE : TopologicalSpace E]
  /-- It is Hausdorff. -/
  [t2E : T2Space E]
  /-- The deck transformations. -/
  [actE : MulAction (Multiplicative (A × ZMod L)) E]
  /-- They are homeomorphisms. -/
  [contE : ContinuousConstSMul (Multiplicative (A × ZMod L)) E]
  /-- The orientation. -/
  O : singularChain Y 4 → Y → Prop
  /-- The projection. -/
  proj : C(Y, X)
  /-- The covering. -/
  q : C(E, ↥Tᶜ)
  /-- The values. -/
  b : E → A × ZMod L
  /-- The inclusion of the cover. -/
  incl : C(E, Y)
  isOrientation : IsOrientation O
  mapsOrientation_smul : ∀ c : Multiplicative (A × ZMod L),
    MapsOrientation ((Homeomorph.smul c : Y ≃ₜ Y) : C(Y, Y)) O O
  isCocycleCover : IsCocycleCover
    (fun e => (aA (singularSimplexMap 1 (subsetInclusion Tᶜ) e), d e)) q b
  isCoveringMap : IsCoveringMap q
  q_smul : ∀ (c : Multiplicative (A × ZMod L)) (y : E), q (c • y) = q y
  b_smul : ∀ (c : Multiplicative (A × ZMod L)) (y : E),
    b (c • y) = Multiplicative.toAdd c + b y
  isOpenEmbedding_incl : IsOpenEmbedding incl
  mapsOrientation_incl :
    MapsOrientation incl (pullbackOrientation q (pullbackOrientation (subsetInclusion Tᶜ) OX)) O
  incl_smul : ∀ (c : Multiplicative (A × ZMod L)) (y : E), incl (c • y) = c • incl y
  range_incl : range incl = proj ⁻¹' Tᶜ
  proj_incl : ∀ y, proj (incl y) = q y
  proj_smul : ∀ (c : Multiplicative (A × ZMod L)) (y : Y), proj (c • y) = proj y
  exists_smul_eq : ∀ y y' : Y, proj y = proj y' → ∃ c : Multiplicative (A × ZMod L), c • y = y'
  smul_eq_self_iff : ∀ (c : Multiplicative (A × ZMod L)) (y : Y),
    c • y = y ↔ c = 1 ∨ proj y ∈ T ∧ (Multiplicative.toAdd c).1 = 0
  hasFlatChartAt : ∀ y, proj y ∈ T → HasFlatChartAt 4 2 (proj ⁻¹' T) y

attribute [local instance] BranchedCover.topY BranchedCover.t2Y BranchedCover.compactY
  BranchedCover.actY BranchedCover.contY BranchedCover.topE BranchedCover.t2E BranchedCover.actE
  BranchedCover.contE

variable [T2Space X] [CompactSpace X]

/-- **The branched cover of two cocycles.** -/
theorem exists_branchedCover [Fintype A] [NeZero L] {OX : singularChain X 4 → X → Prop}
    (hOX : IsOrientation OX) {T : Set X} (hT : IsClosed T)
    (hflat : ∀ x ∈ T, HasFlatChartAt 4 2 T x) {aA : singularCochain X A 1}
    (haA : aA ∈ singularCocyclesB ℤ X A 1) {d : singularCochain ↥Tᶜ (ZMod L) 1}
    (hd : d ∈ singularCocyclesB ℤ ↥Tᶜ (ZMod L) 1)
    (hmer : ∀ x ∈ T, ∀ U ∈ 𝓝 x, ∃ (y : ↥Tᶜ) (γ : Path y y),
      (∀ t, (γ t : X) ∈ U) ∧ d (ofPath γ) = 1) :
    Nonempty (BranchedCover OX T aA d) := by
  classical
  have hXm : ∀ x : X, ∃ C : Set (EuclideanSpace ℝ (Fin 4)), Convex ℝ C ∧
      ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source := fun x => by
    obtain ⟨e, hx, -⟩ := hOX x
    exact ⟨univ, convex_univ, e.transHomeomorph (Homeomorph.Set.univ _).symm, hx⟩
  have := locallyPathConnectedSpace_of_convexModel hXm
  -- the unbranched cover
  obtain ⟨X₁, _, _, p₁, b₁, hq₁, hp₁, hbt₁⟩ :=
    exists_isCocycleCover haA (exists_primitive_near hXm haA)
  have hc₁ : IsCoveringMap p₁ := hq₁.toMultiplicative.isCoveringMap
  have : T2Space X₁ := hc₁.t2Space
  have : CompactSpace X₁ := hq₁.toMultiplicative.compactSpace_of_finite
  have : ContinuousConstSMul (Multiplicative A) X₁ :=
    ⟨fun γ => hq₁.continuous_const_vadd γ.toAdd⟩
  set T₁ : Set X₁ := p₁ ⁻¹' T
  have hT₁ : IsClosed T₁ := hT.preimage p₁.continuous
  -- the cover of the complement
  have hop : IsOpenEmbedding (subsetInclusion Tᶜ) := hT.isOpen_compl.isOpenEmbedding_subtypeVal
  have hTm : ∀ x : ↥Tᶜ, ∃ C : Set (EuclideanSpace ℝ (Fin 4)), Convex ℝ C ∧
      ∃ Φ : OpenPartialHomeomorph ↥Tᶜ C, x ∈ Φ.source :=
    convexModel_of_isLocalHomeomorph hXm hop.isLocalHomeomorph
  have := locallyPathConnectedSpace_of_convexModel hTm
  set a : singularCochain ↥Tᶜ (A × ZMod L) 1 :=
    fun e => (aA (singularSimplexMap 1 (subsetInclusion Tᶜ) e), d e) with hadef
  have ha : a ∈ singularCocyclesB ℤ ↥Tᶜ (A × ZMod L) 1 := by
    refine mem_singularCocycles_iff.2 (funext fun τ => ?_)
    have h1 := congrFun (mem_singularCocycles_iff.1
      (singularCocycleMap ℤ A 1 (subsetInclusion Tᶜ) ⟨aA, haA⟩).2) τ
    have h2 := congrFun (mem_singularCocycles_iff.1 hd) τ
    rw [singularCoboundary_apply_eq_sum, Pi.zero_apply] at h1 h2 ⊢
    simp only [coe_singularCocycleMap, singularCochainMap_apply] at h1
    refine Prod.ext ?_ ?_
    · simpa [hadef, Prod.fst_sum] using h1
    · simpa [hadef, Prod.snd_sum] using h2
  obtain ⟨E, _, _, q, b, hqE, hp, hbtE⟩ :=
    exists_isCocycleCover ha (exists_primitive_near hTm ha)
  have hcE : IsCoveringMap q := hqE.toMultiplicative.isCoveringMap
  have : T2Space E := hcE.t2Space
  have : ContinuousConstSMul (Multiplicative (A × ZMod L)) E :=
    ⟨fun γ => hqE.continuous_const_vadd γ.toAdd⟩
  have hqt : ∀ (c : Multiplicative (A × ZMod L)) (y : E), q (c • y) = q y := fun c y =>
    hqE.apply_eq_iff_mem_orbit.2 ⟨c.toAdd, rfl⟩
  have hbt : ∀ (c : Multiplicative (A × ZMod L)) (y : E),
      b (c • y) = Multiplicative.toAdd c + b y := fun c y => hbtE c.toAdd y
  have := locallyPathConnectedSpace_of_convexModel
    (convexModel_of_isLocalHomeomorph hTm hcE.isLocalHomeomorph)
  -- the lift to the unbranched cover
  obtain ⟨h₂, h₂p, h₂b⟩ := hp₁.exists_lift hc₁.isLocalHomeomorph
    ((subsetInclusion Tᶜ).comp q) (fun y => (b y).1) fun e => by
      have h := congrArg Prod.fst (hp.edge e)
      simp only [hadef, Prod.fst_add] at h
      rw [← h]
      exact congrArg _ (congrArg aA (ext_toMap fun _ => rfl))
  have hmem : ∀ y, h₂ y ∈ T₁ᶜ := fun y hy => (q y).2 (by
    have : p₁ (h₂ y) ∈ T := hy
    rwa [h₂p] at this)
  let p₂ : C(E, ↥T₁ᶜ) := ⟨fun y => ⟨h₂ y, hmem y⟩, h₂.continuous.subtype_mk _⟩
  have hT₁m := convexModel_of_isLocalHomeomorph
    (convexModel_of_isLocalHomeomorph hXm hc₁.isLocalHomeomorph)
    hT₁.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have := locallyPathConnectedSpace_of_convexModel hT₁m
  let p₁' : ↥T₁ᶜ → ↥Tᶜ := Tᶜ.restrictPreimage p₁
  have hcp₁' : IsCoveringMap p₁' := hc₁.restrictPreimage Tᶜ
  have hc₂ : IsCoveringMap p₂ := hcE.of_comp_eq hcp₁' p₂.continuous
    (funext fun y => Subtype.ext (h₂p y))
  have hsame : ∀ y y', p₂ y = p₂ y' ↔ q y = q y' ∧ (b y).1 = (b y').1 := fun y y' => by
    refine ⟨fun h => ⟨Subtype.ext ?_, ?_⟩, fun h => Subtype.ext (hp₁.eq_of_eq ?_ ?_)⟩
    · show ((subsetInclusion Tᶜ).comp q) y = ((subsetInclusion Tᶜ).comp q) y'
      rw [← h₂p, ← h₂p]
      exact congrArg (fun w : ↥T₁ᶜ => p₁ w) h
    · rw [← h₂b, ← h₂b]
      exact congrArg (fun w : ↥T₁ᶜ => b₁ w) h
    · show p₁ (h₂ y) = p₁ (h₂ y')
      rw [h₂p, h₂p]
      exact congrArg Subtype.val h.1
    · show b₁ (h₂ y) = b₁ (h₂ y')
      rw [h₂b, h₂b, h.2]
  let t : Multiplicative (A × ZMod L) := Multiplicative.ofAdd (0, 1)
  let σ : E ≃ₜ E := Homeomorph.smul t
  have hσ : ∀ (m : ℕ) (y : E), (σ ^ (m : ℤ)) y = t ^ m • y := fun m y => by
    rw [zpow_natCast]
    induction m generalizing y with
    | zero =>
      rw [pow_zero, pow_zero, one_smul]
      rfl
    | succ m ih =>
      rw [pow_succ, pow_succ, mul_smul]
      exact ih (t • y)
  have htl : ∀ l : ZMod L, t ^ l.val = Multiplicative.ofAdd ((0 : A), l) := fun l => by
    rw [← ofAdd_nsmul]
    exact congrArg _ (Prod.ext (by simp) (by simp))
  have hcard : ∀ w, Nat.card (p₂ ⁻¹' {w}) = L := fun w => by
    obtain ⟨e, he, heb⟩ := hp.exists_point (p₁' w) (b₁ w.1, 0)
    have hew : p₂ e = w := by
      refine Subtype.ext (hp₁.eq_of_eq ?_ ?_)
      · show p₁ (h₂ e) = _
        rw [h₂p]
        exact congrArg Subtype.val he
      · show b₁ (h₂ e) = _
        rw [h₂b, heb]
    let f : ZMod L → p₂ ⁻¹' {w} := fun l => ⟨Multiplicative.ofAdd ((0 : A), l) • e, by
      show p₂ _ = w
      rw [← hew, hsame, hqt, hbt]
      exact ⟨rfl, by simp⟩⟩
    have hf : Bijective f := by
      refine ⟨fun l l' h => ?_, fun ⟨y, hy⟩ => ⟨(b y).2, Subtype.ext (hp.eq_of_eq ?_ ?_)⟩⟩
      · have h1 : b (Multiplicative.ofAdd ((0 : A), l) • e) =
            b (Multiplicative.ofAdd ((0 : A), l') • e) := congrArg b (congrArg Subtype.val h)
        rw [hbt, hbt] at h1
        exact congrArg Prod.snd (add_right_cancel h1)
      · exact ((hqt _ _).trans ((hsame y e).1 (hy.trans hew.symm)).1.symm)
      · show b (_ • e) = b y
        rw [hbt, heb]
        refine Prod.ext ?_ (add_zero _)
        show (0 : A) + b₁ w.1 = (b y).1
        rw [zero_add, ((hsame y e).1 (hy.trans hew.symm)).2, heb]
    rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_zmod]
  have hbr : IsTotallyBranched p₂ σ := by
    refine ⟨fun y => (hsame _ _).2 ⟨hqt t y, ?_⟩, fun y y' h => ?_, fun x hx U hU => ?_⟩
    · show (b (t • y)).1 = _
      rw [hbt]
      simp [t]
    · obtain ⟨hq', hb'⟩ := (hsame y y').1 h
      refine ⟨(((b y').2 - (b y).2).val : ℤ), hp.eq_of_eq ?_ ?_⟩
      · rw [hσ, hqt, hq']
      · rw [hσ, htl, hbt]
        exact Prod.ext (by simpa using hb') (by simp)
    · obtain ⟨e₁, hxe, he₁⟩ := hc₁.isLocalHomeomorph x
      have hV : p₁ '' (e₁.source ∩ interior U) ∈ 𝓝 (p₁ x) :=
        (hc₁.isLocalHomeomorph.isOpenMap _ (e₁.open_source.inter isOpen_interior)).mem_nhds
          ⟨x, ⟨hxe, mem_interior_iff_mem_nhds.2 hU⟩, rfl⟩
      obtain ⟨y₀, γ, hγ, hdγ⟩ := hmer (p₁ x) hx _ hV
      have hsym : ∀ s, e₁.symm (γ s : X) ∈ e₁.source ∩ interior U ∧
          p₁ (e₁.symm (γ s : X)) = γ s := fun s => by
        obtain ⟨v, hv, hvy⟩ := hγ s
        rw [← hvy, he₁, e₁.left_inv hv.1]
        exact ⟨hv, rfl⟩
      set v₀ := e₁.symm (y₀ : X)
      have hv₀ : p₁ v₀ = y₀ := by
        have := (hsym 0).2
        rwa [γ.source] at this
      obtain ⟨e, he, heb⟩ := hp.exists_point y₀ (b₁ v₀, 0)
      obtain ⟨e', he', hb', Γ, hΓ⟩ := hp.exists_pathLift hcE e (γ.cast he rfl)
      have hlift : ∀ s, h₂ (Γ s) = e₁.symm (γ s : X) := by
        have hcont : Continuous fun s => e₁.symm (γ s : X) :=
          e₁.continuousOn_symm.comp_continuous (continuous_subtype_val.comp γ.continuous)
            fun s => by
            obtain ⟨v, hv, hvy⟩ := hγ s
            rw [← hvy, he₁]
            exact e₁.map_source hv.1
        refine congrFun (hc₁.eq_of_comp_eq (h₂.continuous.comp Γ.continuous) hcont
          (funext fun s => ?_) 0 ?_)
        · show p₁ (h₂ (Γ s)) = p₁ _
          rw [h₂p, (hsym s).2]
          exact congrArg Subtype.val (hΓ s)
        · show h₂ (Γ 0) = _
          rw [Γ.source, γ.source]
          refine hp₁.eq_of_eq ?_ ?_
          · rw [h₂p]
            exact (congrArg Subtype.val he).trans hv₀.symm
          · rw [h₂b, heb]
      have hend : h₂ e' = v₀ := by
        have := hlift 1
        rwa [Γ.target, γ.target] at this
      have hσe : σ e = e' := by
        refine hp.eq_of_eq ((hqt t e).trans (he.trans he'.symm)) ?_
        show b (t • e) = b e'
        rw [hbt, heb]
        refine Prod.ext ?_ ?_
        · rw [← h₂b e', hend]
          simp [t]
        · rw [hb', heb]
          show (1 : ZMod L) + 0 = 0 + d (ofPath (γ.cast he rfl))
          rw [show ofPath (γ.cast he rfl) = ofPath γ from
            ext_toMap fun s => by rw [toMap_ofPath, toMap_ofPath]; rfl, hdγ, add_comm]
      refine ⟨e, hσe ▸ ⟨Γ, fun s => ?_⟩⟩
      show h₂ (Γ s) ∈ U
      rw [hlift]
      exact interior_subset (hsym s).1.2
  have hL : 0 < L := NeZero.pos L
  -- the action on the completion
  let _ : MulAction (Multiplicative (A × ZMod L)) X₁ :=
    MulAction.compHom X₁ (AddMonoidHom.fst A (ZMod L)).toMultiplicative
  have : ContinuousConstSMul (Multiplicative (A × ZMod L)) X₁ :=
    ⟨fun c => continuous_const_smul ((AddMonoidHom.fst A (ZMod L)).toMultiplicative c)⟩
  have hsmul₁ : ∀ (c : Multiplicative (A × ZMod L)) (x : X₁),
      c • x = (Multiplicative.toAdd c).1 +ᵥ x := fun c x => rfl
  have hp₁t : ∀ (u : A) (x : X₁), p₁ (u +ᵥ x) = p₁ x := fun u x =>
    hq₁.apply_eq_iff_mem_orbit.2 ⟨u, rfl⟩
  have hG : ∀ (c : Multiplicative (A × ZMod L)) (y : E), (p₂ (c • y) : X₁) = c • (p₂ y : X₁) :=
    fun c y => by
    rw [hsmul₁]
    show h₂ (c • y) = (Multiplicative.toAdd c).1 +ᵥ h₂ y
    refine hp₁.eq_of_eq ?_ ?_
    · rw [hp₁t, h₂p, h₂p]
      exact congrArg Subtype.val (hqt c y)
    · rw [hbt₁, h₂b, h₂b, hbt]
      rfl
  have hZ : ∀ (c : Multiplicative (A × ZMod L)), ∀ x ∈ T₁, c • x ∈ T₁ := fun c x hx => by
    rw [hsmul₁]
    show p₁ ((Multiplicative.toAdd c).1 +ᵥ x) ∈ T
    rwa [hp₁t]
  let _ := completionAction (p := p₂) hZ
  have := continuousConstSMul_completion (p := p₂) hG hZ
  have : T2Space (Completion p₂) := Completion.t2Space
  have : CompactSpace (Completion p₂) := compactSpace_completion hT₁ hc₂ fun w =>
    (Nat.card_pos_iff.1 ((hcard w).symm ▸ hL)).2
  -- the orientation
  let OE := pullbackOrientation q (pullbackOrientation (subsetInclusion Tᶜ) OX)
  have hOE : IsOrientation OE :=
    (hOX.pullback hop.isLocalHomeomorph).pullback hcE.isLocalHomeomorph
  obtain ⟨OY, hOY, hι⟩ := hbr.exists_orientation hc₂ hL hcard
    (fun x hx => hasFlatChartAt_preimage hc₁.isLocalHomeomorph (hflat _ hx)) hOE
  refine ⟨{
    Y := Completion p₂
    E := E
    O := OY
    proj := p₁.comp ⟨Completion.proj, Completion.continuous_proj⟩
    q := q
    b := b
    incl := coverInclusion hc₂
    isOrientation := hOY
    mapsOrientation_smul := fun c => hbr.mapsOrientation_completion hc₂ hc₂ hOE hOY hOY hι hι
      (Homeomorph.smul c).isOpenEmbedding
      (g := ((Homeomorph.smul c : E ≃ₜ E) : C(E, E)))
      (mapsOrientation_pullbackOrientation_of_comp_eq (Homeomorph.smul c).injective
        (Homeomorph.smul c).isOpenMap fun y => hqt c y)
      fun _ => rfl
    isCocycleCover := hp
    isCoveringMap := hcE
    q_smul := hqt
    b_smul := hbt
    isOpenEmbedding_incl := Completion.isOpenEmbedding_ofCover hc₂.continuous
    mapsOrientation_incl := hι
    incl_smul := fun _ _ => rfl
    range_incl := ?_
    proj_incl := h₂p
    proj_smul := fun c u => ?_
    exists_smul_eq := fun u u' h => ?_
    smul_eq_self_iff := fun c u => ?_
    hasFlatChartAt := fun u hu => ?_ }⟩
  · ext u
    refine ⟨?_, fun hu => ?_⟩
    · rintro ⟨y, rfl⟩
      exact hmem y
    · obtain ⟨y, rfl⟩ := Completion.exists_ofCover_of_proj_notMem (u := u) hu
      exact ⟨y, rfl⟩
  · show p₁ (Completion.proj (c • u)) = p₁ (Completion.proj u)
    rw [proj_completion_smul hG hZ, hsmul₁, hp₁t]
  · rcases Completion.exists_eq u with ⟨y, rfl⟩ | ⟨w, rfl⟩ <;>
      rcases Completion.exists_eq u' with ⟨y', rfl⟩ | ⟨w', rfl⟩
    · obtain ⟨c, hc⟩ := hqE.apply_eq_iff_mem_orbit.1
        (Subtype.ext (((h₂p y').symm.trans h.symm).trans (h₂p y)) : q y' = q y)
      exact ⟨Multiplicative.ofAdd c, congrArg Completion.ofCover hc⟩
    · exact absurd (show p₁ (h₂ y) ∈ T from (show p₁ (h₂ y) = p₁ w' from h) ▸ w'.2) (hmem y)
    · exact absurd (show p₁ (h₂ y') ∈ T from (show p₁ w = p₁ (h₂ y') from h) ▸ w.2) (hmem y')
    · obtain ⟨u, hu⟩ := hq₁.apply_eq_iff_mem_orbit.1 (show p₁ w' = p₁ w from h.symm)
      exact ⟨Multiplicative.ofAdd (u, 0), congrArg Completion.ofBranch (Subtype.ext hu)⟩
  · rw [completion_smul_eq_self_iff hZ]
    refine ⟨?_, ?_⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨hu, hc⟩)
      · left
        have := congrArg b hy
        rw [hbt, add_eq_right] at this
        exact Multiplicative.toAdd.injective this
      · refine Or.inr ⟨hu, ?_⟩
        rw [hsmul₁] at hc
        have := congrArg b₁ hc
        rwa [hbt₁, add_eq_right] at this
    · rintro (rfl | ⟨hu, hc⟩)
      · rcases Completion.exists_eq u with ⟨y, rfl⟩ | ⟨w, rfl⟩
        · exact Or.inl ⟨y, one_smul _ y, rfl⟩
        · exact Or.inr ⟨w.2, one_smul _ _⟩
      · refine Or.inr ⟨hu, ?_⟩
        rw [hsmul₁, hc, zero_vadd]
  · rw [Completion.eq_ofBranch_of_proj_mem (u := u) hu]
    exact hbr.hasFlatChartAt hc₂ hL hcard ⟨_, hu⟩
      (hasFlatChartAt_preimage hc₁.isLocalHomeomorph (hflat _ hu))

end FarTopology.CG

end
