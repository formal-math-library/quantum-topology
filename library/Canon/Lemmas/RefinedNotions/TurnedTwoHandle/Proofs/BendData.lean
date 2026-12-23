/-
The isomorphism of a bend does not depend on the circles that describe it.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Moving
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.NearBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CoreLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.BodyTowers
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.DyingLoops

/-!
# The circles of a bend

A bend of a side adds a handle to its boundary, which is described by a circle, a dual circle and an
identification of the old surface with the new one after surgery. There are many choices of these
data in the ball of the bend. In a theory of bends in which towers agree they all give the same pair
of handlebodies and the same isomorphism.

## Main definitions

* `RefinedNotions.IsBendDatum`: the data of a bend.

## Main results

* `RefinedNotions.IsBendDatum.exists_bendIso_eq`: all data give the same isomorphism.
-/

noncomputable section

open CategoryTheory Set Function Metric FundamentalGroup Canon FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff Topology

universe u v

namespace RefinedNotions

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Pairs

variable {F₁ F : BasedSurface} {K K' : Cut F} {e : K.Dual} {e' : K'.Dual}

/-- Bends of pairs are equal when their second handlebodies are, and so are the pairs over which the
circles bound on both sides. -/
theorem bend_eq_of_sum_eq {P : BodyPair K.base} {P' : BodyPair K'.base} (h : P.sum K = P'.sum K')
    (hu : (P.bend K e).upper = (P'.bend K' e').upper) : P.bend K e = P'.bend K' e' := by
  have h0 := congrArg BodyPair.lower h
  have hl : (P.bend K e).lower = (P'.bend K' e').lower := h0
  have key : ∀ {K : Cut F} (e : K.Dual) (P : BodyPair K.base), ∃ κ,
      (P.bend K e).label = chernLabel (P.bend K e).lower (P.bend K e).upper κ ∧
        ∀ z ∈ (P.sum K).label, z.1 κ = z.2 := fun {K} e P => by
    obtain ⟨κ₀, hκ₀⟩ := P.exists_label
    obtain ⟨κ, hκ⟩ := K.exists_liftsClass κ₀
    refine ⟨κ, ?_, fun z hz => ?_⟩
    · show K.label _ P.label = _
      rw [hκ₀, Cut.label_chernLabel_dual hκ]
      rfl
    · change z ∈ K.label _ P.label at hz
      rw [hκ₀, Cut.label_chernLabel hκ] at hz
      exact hz.2
  obtain ⟨κ, hκ, hs⟩ := key e P
  obtain ⟨κ', hκ', hs'⟩ := key e' P'
  refine BodyPair.ext hl hu ?_
  have hmono : (P.bend K e).label ⊆ (P.sum K).label := Cut.label_mono subset_union_left subset_rfl
  rw [hκ] at hmono ⊢
  rw [hκ', ← hl, ← hu]
  refine Set.ext fun z => and_congr_right fun hz => ?_
  have h1 : (z.1, z.1 κ) ∈ (P.sum K).label := hmono ⟨hz, rfl⟩
  rw [h] at h1
  rw [hs' _ h1]

variable {G H : Type*} [Group G] [Group H] {ι : FundamentalGroup F₁ F₁.point →* G} {κ : G →* H}
  {ρ : FundamentalGroup F F.point →* G} {P : BodyPair F₁}

/-- Loops off the circle of a tower with one handle die under the homomorphism if and only if they
bound in the second handlebody after surgery. -/
theorem mem_ker_iff_of_lifts (hP : P.upper = (κ.comp ι).ker) {h : Diffeo F₁ K.base}
    {ρ₁ : FundamentalGroup K.base K.base.point →* G} (h₁ : ρ₁.comp h.loops = ι)
    (hK : K.Lifts ρ₁ ρ) (p : Path F.point F.point) (hp : ∀ t, p t ∉ K.curve.range) :
    fromPath (.mk p) ∈ (κ.comp ρ).ker ↔ fromPath (.mk (K.loop p hp)) ∈ (P.move h).upper := by
  obtain ⟨x, hx⟩ := h.loops_surjective (fromPath (.mk (K.loop p hp)))
  have h2 : ρ (fromPath (.mk p)) = ι x := by
    rw [hK.apply_eq p (K.loop p hp) hp fun t => rfl, ← hx, ← h₁]
    rfl
  have h3 : ∀ y, h.symm.loops (h.loops y) = y := DFunLike.congr_fun h.loops_symm_comp
  rw [← hx]
  show κ (ρ _) = 1 ↔ h.loops x ∈ P.upper.map h.loops
  rw [h2]
  refine ⟨fun h => ⟨x, hP ▸ h, rfl⟩, fun ⟨y, hy, hyx⟩ => ?_⟩
  have h4 : y = x := by rw [← h3 y, hyx, h3]
  have h5 := h4 ▸ hy
  rwa [hP] at h5

/-- **Second handlebodies of bends.** Two towers with one handle lie over one homomorphism. If the
second dual circle bounds over the first handle, the first handlebody lies in the second one. -/
theorem upper_bend_le (hP : P.upper = (κ.comp ι).ker) {h : Diffeo F₁ K.base}
    {h' : Diffeo F₁ K'.base} (ht : (Tower.handle K e (.move h .refl)).IsOver ι κ ρ)
    (ht' : (Tower.handle K' e' (.move h' .refl)).IsOver ι κ ρ)
    (he : ((P.move h).bend K e).upper.Bounds e'.curve) :
    ((P.move h).bend K e).upper ≤ ((P.move h').bend K' e').upper := by
  obtain ⟨ρ₁, h₁, hK, hb⟩ := ht
  obtain ⟨ρ₂, h₂, hK', -⟩ := ht'
  obtain ⟨n, a, ha⟩ := ((P.move h).bend K e).exists_upper
  have hM := Cut.adds_addDual e (P.move h).normal_upper
  have hM' := Cut.adds_addDual e' (P.move h').normal_upper
  have hle : ((P.move h).bend K e).upper ≤ (κ.comp ρ).ker :=
    ha.isOfSystem.le_of_forall_mem inferInstance e hM.bounds hb fun p hp hpM =>
      (mem_ker_iff_of_lifts hP h₁ hK p fun t ht => hp t (.inl ht)).2
        ((hM.mem_iff p _ hp fun t => rfl).1 hpM)
  exact ha.isOfSystem.le_of_forall_mem ((P.move h').bend K' e').normal_upper e' he hM'.bounds
    fun p hp hpM => (hM'.mem_iff p _ hp fun t => rfl).2
      ((mem_ker_iff_of_lifts hP h₂ hK' p fun t ht => hp t (.inl ht)).1 (hle hpM))

end Pairs

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {M : ModelTheory bodyPairs C} {R : SideReading S M.toBendTheory} {U V : BasedSide X}
  {ψ : OpenPartialHomeomorph X.carrier E3}

/-- The circle, the dual one and the identification of the old surface with the new one after
surgery belong to the bend in the chart `ψ`: both circles bound discs in its ball, the first one in
the new side `V` and the second one outside it, and off the ball the surfaces are identified as
subsets of the manifold. -/
structure IsBendDatum {M : Type*} [TopologicalSpace M] (ψ : OpenPartialHomeomorph M E3) (V : Set M)
    {F G : BasedSurface} (i : C(F, M)) (j : C(G, M)) {K : Cut G} (e : K.Dual)
    (h : Diffeo F K.base) : Prop where
  curve : BoundsIn j K.curve (closure V ∩ ψ.symm '' closedBall 0 128)
  dual : BoundsIn j e.curve (Vᶜ ∩ ψ.symm '' closedBall 0 128)
  apply_eq (x : F) (y : G) (hxy : i x = j y) (hx : i x ∉ ψ.symm '' closedBall 0 128) :
    h x = K.cap.toFun y

/-- The ball of a bend misses some core of the side that touches its boundary in the basepoint. -/
theorem exists_isSplitting_core_off (hψ : IsBendIn ψ U.carrier V.carrier)
    (hw : X.basepoint ∉ ψ.source) : ∃ (f a k : X.carrier → ℝ) (Z : X.carrier → E3),
      IsMorseFunction (𝓡 3) f ∧ IsSplitting f Z a ∧ IsSplitting f Z k ∧ a X.basepoint = 0 ∧
        k X.basepoint = 0 ∧ (∀ x, x ≠ X.basepoint → a x ≤ 0 → k x < 0) ∧
          U.carrier = {x | k x < 0} ∧ ψ.symm '' closedBall 0 128 ⊆ {x | a x ≤ 0}ᶜ := by
  obtain ⟨f, a, k, Z, hf, ha, hk, haw, hkw, hlow, hU⟩ := exists_isSplitting_core U
  have hN : IsClosed {x | a x ≤ 0} := isClosed_le ha.cut.contMDiff.continuous continuous_const
  have h0 : (0 : E3) ∈ ψ.target := hψ.closedBall_subset (mem_closedBall_self (by norm_num))
  have hs := ψ.map_target h0
  have hfr : ψ.symm 0 ∈ frontier U.carrier :=
    (Bridge.Stable.mem_frontier_iff_flat hψ.mem_maximalAtlas (fun x hx => (hψ.mem_iff x hx).1)
      hs).2 (by
        rw [ψ.right_inv h0]
        simp [BirthModel.flat])
  have hk0 : k (ψ.symm 0) = 0 :=
    frontier_lt_subset_eq hk.cut.contMDiff.continuous continuous_const (hU ▸ hfr)
  obtain ⟨d, hd, hdN⟩ := exists_isSlide_shrink (mem_singleton X.basepoint) hψ.mem_maximalAtlas
    (disjoint_singleton_right.2 hw) (by norm_num) hψ.closedBall_subset
    (fun x hx => (hψ.mem_iff x hx).1) (hN.isOpen_compl.mem_nhds fun hx =>
      (hlow _ (fun e => hw (e ▸ hs)) hx).ne hk0)
  have hdw : d X.basepoint = X.basepoint := d.map_basepoint
  have hdU : ∀ x, d x ∈ U.carrier ↔ x ∈ U.carrier := fun x => by
    conv_lhs => rw [← hd.image_eq]
    exact d.toDiffeomorph.injective.mem_set_image
  refine ⟨f ∘ d.toDiffeomorph, a ∘ d.toDiffeomorph, k ∘ d.toDiffeomorph, _,
    ⟨hf.1.comp d.toDiffeomorph.contMDiff, fun x hx => (hf.2 _
      ((isCriticalPoint_comp_diffeomorph_iff _).1 hx)).comp_diffeomorph _⟩,
    HandleCalculus.isSplitting_comp_diffeomorph hf.1 ha d.toDiffeomorph,
    HandleCalculus.isSplitting_comp_diffeomorph hf.1 hk d.toDiffeomorph,
    (congrArg a hdw).trans haw, (congrArg k hdw).trans hkw, fun x hx hax => hlow _
      (fun e => hx (d.toDiffeomorph.injective (e.trans hdw.symm))) hax, Set.ext fun x => ?_,
    fun x hx hax => hdN ⟨x, hx, rfl⟩ hax⟩
  rw [← hdU, hU]
  rfl

/-- **All data of a bend give the same isomorphism.** -/
theorem IsBendDatum.exists_bendIso_eq (hT : M.toBendTheory.TowersAgree)
    (hψ : IsBendIn ψ U.carrier V.carrier) (hw : X.basepoint ∉ ψ.source) {K K' : Cut (R.surface V)}
    {e : K.Dual} {e' : K'.Dual} {h : Diffeo (R.surface U) K.base}
    {h' : Diffeo (R.surface U) K'.base} (H : IsBendDatum ψ V.carrier (R.incl U) (R.incl V) e h)
    (H' : IsBendDatum ψ V.carrier (R.incl U) (R.incl V) e' h')
    (hP : M.toBendTheory.bend K e (M.toBendTheory.move h (R.pair U)) = R.pair V) :
    ∃ hP' : M.toBendTheory.bend K' e' (M.toBendTheory.move h' (R.pair U)) = R.pair V,
      M.toBendTheory.map h rfl ≪≫ M.toBendTheory.bendIso K e (M.toBendTheory.move h (R.pair U)) ≪≫
          eqToIso (congrArg M.toBendTheory.obj hP) =
        M.toBendTheory.map h' rfl ≪≫
          M.toBendTheory.bendIso K' e' (M.toBendTheory.move h' (R.pair U)) ≪≫
            eqToIso (congrArg M.toBendTheory.obj hP') := by
  obtain ⟨f, a, k, Z, hf, ha, hk, haw, hkw, hlow, hU, hball⟩ := exists_isSplitting_core_off hψ hw
  obtain ⟨Φ, hΦ⟩ := exists_isFlowOf ha.pseudoGradient.contMDiff_field
  obtain ⟨G, G', _, _, s, χ, θ, hs⟩ := R.exists_isCoreCollar hf hΦ ha hk haw hkw hlow hU
  -- the bend in a chart off the core
  have hN : IsOpen {x | a x ≤ 0}ᶜ :=
    (isClosed_le ha.cut.contMDiff.continuous continuous_const).isOpen_compl
  have ht : ∀ {K : Cut (R.surface V)} {e : K.Dual} {h : Diffeo (R.surface U) K.base},
      IsBendDatum ψ V.carrier (R.incl U) (R.incl V) e h →
        R.IsTower {x | a x ≤ 0} U (.handle K e (.move h .refl)) := fun H =>
    SideReading.IsTower.refl.bend (isBendIn_restr hψ hN hball) (fun h => hw h.1)
      (disjoint_left.2 fun x hx => interior_subset hx.2) H.curve H.dual H.apply_eq
  -- both towers lie over one homomorphism and have the same discs
  have hid : (BasedDiffeomorphism.id X).toDiffeomorph '' V.carrier = V.carrier := image_id _
  have hA : {x | a x ≤ 0}ᶜ ⊆ {x | 0 ≤ a x} := fun x (hx : ¬a x ≤ 0) => (not_le.1 hx).le
  have hχ := hs.isCollarCocycle (W := U) hs.continuousOn fun _ _ => rfl
  have hχU := hχ.isCocycleOn.isLocalCocycle_comp (R.incl U).continuous
    (SideReading.IsTower.refl.incl_mem_inter hs.frontier_inter hA haw.ge)
  obtain ⟨ρ, hρ, hρ'⟩ := hs.exists_isOver haw hχ hχU hs.frontier_inter (ht H) (ht H')
    (fun _ _ => rfl) hid (g := .refl _) fun _ => rfl
  rw [hs.holonomy_eq _ hχ hχU] at hρ
  have hd : Tower.SameDiscs (.move (.refl _) (.handle K e (.move h .refl)))
      (.handle K' e' (.move h' .refl)) := (ht H).sameDiscs (ht H') hs.frontier_inter hs.extendsOff
    (fun _ _ => rfl) hid (g := .refl _) fun _ => rfl
  -- the pairs are equal
  have hr : (Diffeo.refl (R.surface V)).IsTrivial := .id _
  have hρ₀ := hρ
  rw [Diffeo.loops_refl, MonoidHom.comp_id] at hρ₀
  obtain ⟨hsum, -⟩ := hT (t := .move (.refl _) (.handle K e (.move h .refl))) (R.pair U)
    hs.injective_holonomy hs.upper_eq hρ hρ' hd
  have hVc : ∀ x, R.incl V x ∈ V.carrierᶜ := fun x => by
    obtain ⟨_, _, l, _, _, _, hl, _, _, _, hV⟩ := exists_isSplitting_core V
    have hx := R.range_incl V ▸ mem_range_self (f := R.incl V) x
    rw [hV] at hx ⊢
    exact (frontier_lt_subset_eq hl.cut.contMDiff.continuous continuous_const hx).not_lt
  have hb : (((R.pair U).move h).bend K e).upper.Bounds e'.curve := by
    obtain ⟨D, hD, hDV, hDe⟩ := H'.dual
    have hb : BoundsIn (R.incl V) e'.curve V.carrierᶜ := ⟨D, hD, fun x hx => (hDV hx).1, hDe⟩
    have h1 : (((R.pair U).move h).bend K e).upper = _ :=
      (congrArg BodyPair.upper hP).trans (R.upper_pair V hVc)
    rw [h1]
    exact hb.bounds hVc
  have hP' : M.toBendTheory.bend K' e' (M.toBendTheory.move h' (R.pair U)) = R.pair V :=
    (bend_eq_of_sum_eq ((M.toBendTheory.move_of_isTrivial _ hr _).symm.trans hsum)
      (Body.eq_of_le (BodyPair.exists_upper _) (BodyPair.exists_upper _)
        (upper_bend_le hs.upper_eq hρ₀ hρ' hb))).symm.trans hP
  -- and so are the isomorphisms
  have h1 : ∀ {A B : BodyPair (R.surface V)} (e : A = B)
      (hg : M.toBendTheory.move (.refl (R.surface V)) A = B),
      M.toBendTheory.map (.refl _) hg = eqToIso (congrArg M.toBendTheory.obj e) := by
    rintro A _ rfl hg
    exact M.toBendTheory.map_of_isTrivial _ hr _
  have hp : M.toBendTheory.towerPair (.handle K e (.move h .refl)) (R.pair U) =
    M.toBendTheory.towerPair (.handle K' e' (.move h' .refl)) (R.pair U) := hP.trans hP'.symm
  have h2 := hT.towerBend_map (g := .refl _) hs.injective_holonomy hs.upper_eq hρ hρ' hd
    ((M.toBendTheory.move_of_isTrivial _ hr _).trans hp)
  rw [h1 hp] at h2
  have h3 : ∀ {K : Cut (R.surface V)} (e : K.Dual) (h : Diffeo (R.surface U) K.base),
      M.toBendTheory.towerBend (.handle K e (.move h .refl)) (R.pair U) =
        M.toBendTheory.map h rfl ≪≫ M.toBendTheory.bendIso K e (M.toBendTheory.move h (R.pair U)) :=
    fun e h => congrArg (· ≪≫ M.toBendTheory.bendIso _ e _) (Iso.refl_trans _)
  refine ⟨hP', ?_⟩
  rw [← Iso.trans_assoc, ← Iso.trans_assoc, ← h3, ← h3, ← h2]
  exact ((Iso.trans_assoc _ _ _).trans (congrArg (Iso.trans _) (eqToIso_trans _ _))).symm

end RefinedNotions

end
