/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Multiplication.Obstruction
import Canon.Lemmas.KTheory.PushForward.CovariantMorita
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Pullback
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.SurfaceIso

/-!
# Absorbing twistings of the point

The twisting of the point by the regular representation absorbs every other twisting of the point
with the same fibre. The product of a twisting of a simply connected group with such a twisting is
multiplicative: its exterior square is its pull-back along the multiplication.

## Main definitions

* `Supplements.IsAbsorbing`: twistings of the point that absorb all others.

## Main results

* `Supplements.exists_isAbsorbing`: they exist.
* `Supplements.IsAbsorbing.nonempty_multiplicationIso`: products with them are multiplicative.
-/

noncomputable section

open Topology Set KTheory KTheory.CompactOperatorBundle FurtherProofs.PushForward

namespace Supplements

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section intertwiner

variable {G Y Y' K P P' : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace Y] [Subsingleton Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y'] [Subsingleton Y'] [MulAction G Y'] [ContinuousSMul G Y']
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']

/-- **Twistings of points with equivalent representations** are isomorphic. -/
theorem exists_isBundleMap_of_intertwiner (σ : CompactOperatorBundle G Y K P)
    (σ' : CompactOperatorBundle G Y' K P') {q : P} {q' : P'} {π π' : G → unitary (K →L[ℂ] K)}
    (hq : ∀ g : G, g • q = σ.act q (π g)) (hq' : ∀ g : G, g • q' = σ'.act q' (π' g))
    {V : unitary (K →L[ℂ] K)} (hV : ∀ g, V * π g = π' g * V) (j : Y → Y') :
    ∃ F : P → P', IsBundleMap σ σ' j F := by
  have hu : ∀ p, ∃ u, σ.act q u = p := fun p => σ.exists_act_eq q p (Subsingleton.elim _ _)
  choose u hu using hu
  have hF : ∀ w, σ'.act q' (V * u (σ.act q w)) = σ'.act q' (V * w) := fun w => by
    obtain ⟨e, he⟩ := σ.exists_phase_of_act_eq (hu (σ.act q w))
    rw [he, mul_phase_mul, σ'.act_phase_mul]
  refine ⟨fun p => σ'.act q' (V * u p), ⟨continuous_iff_continuousAt.2 fun p₀ => ?_,
    fun p => Subsingleton.elim _ _, fun p v => ?_, fun g p => ?_⟩⟩
  · obtain ⟨O, hO, hpO, -, w, hw, hw'⟩ := σ.exists_act_lift_near (f := id) (g := fun _ => q)
      isOpen_univ continuous_id.continuousOn continuousOn_const
      (fun _ _ => Subsingleton.elim _ _) (mem_univ p₀)
    refine ((σ'.continuousOn_act_of_strong ((isStrongOn_const V _).mul hw)
      (continuousOn_const (c := q'))).congr fun p hp => ?_).continuousAt (hO.mem_nhds hpO)
    exact (congrArg (fun p => σ'.act q' (V * u p)) (hw' p hp)).symm.trans (hF _)
  · rw [← hu p, σ.act_mul, hF, hF, σ'.act_mul, mul_assoc]
  · rw [← hu p, σ.smul_act, hq, σ.act_mul, hF, hF, σ'.smul_act, hq', σ'.act_mul, ← mul_assoc, hV,
      mul_assoc]

end intertwiner

variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]

/-- The twisting of a point by a unitary representation has a frame that moves with it. -/
theorem exists_pointTwisting {G K : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] (π : G →* unitary (K →L[ℂ] K))
    (hπ : ∀ v, Continuous fun g => (π g).1 v) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction G Q)
      (κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q) (q : Q),
      ∀ g : G, g • q = κ.act q (π g) := by
  let ρ : ProjectiveRep G K := ⟨π, ⟨1, by rw [map_one, one_smul]; rfl⟩,
    fun g g' => ⟨1, norm_one, by rw [map_mul, one_smul]; rfl⟩⟩
  exact ⟨ρ.Frames (WithTrivialAction G PUnit.{1}), inferInstance, inferInstance,
    ρ.twisting (Frame.continuous_conj_of_strong (U := π) fun v => continuousOn_univ.1
      (IsStrongOn.star (u := π) (fun w => (hπ w).continuousOn) v)),
    (WithTrivialAction.mk PUnit.unit, Frame.one), fun g => rfl⟩

/-- **Fell's absorption**: the products of all twistings of the point with one of them, with fibre
of infinite dimension, are isomorphic. -/
theorem exists_absorbedPoint (hK : ¬ FiniteDimensional ℂ K) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction G Q)
      (κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q)
      (Q' : Type) (_ : TopologicalSpace Q') (_ : MulAction G Q')
      (κ' : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q'),
      ∀ {Q₀ : Type} [TopologicalSpace Q₀] [MulAction G Q₀]
        (σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀),
        Nonempty (Pairing σ κ κ' EquivariantMap.fst) := by
  obtain ⟨T₀, hT₀, hd₀⟩ := exists_tensor_self hK
  obtain ⟨θ, hθ, -, hθs⟩ := exists_tensorUnitary hT₀ hd₀
  obtain ⟨R, T, O, hR, hT, hd, hO, -⟩ := exists_regular (G := G) hK hT₀ hd₀ hθ
  obtain ⟨θ', hθ', hθp', hθs'⟩ := exists_tensorUnitary hT hd
  obtain ⟨Q, _, _, κ, q, hq⟩ := exists_pointTwisting R hR
  obtain ⟨Q', _, _, κ', q', hq'⟩ := exists_pointTwisting (θ'.comp (MonoidHom.prod 1 R)) fun v =>
    continuousOn_univ.1 (hθs' (fun _ => 1) R univ (isStrongOn_const 1 _)
      (fun w => (hR w).continuousOn) v)
  refine ⟨Q, _, _, κ, Q', _, _, κ', fun {Q₀} _ _ σ => ?_⟩
  obtain ⟨p, -⟩ := σ.surjective_proj (WithTrivialAction.mk PUnit.unit)
  obtain ⟨π, hπ, hp⟩ := σ.exists_splitting p fun _ => Subsingleton.elim _ _
  let D : UnitaryProduct K K K := ⟨θ', hθp', hθs'⟩
  let e : WithTrivialAction G PUnit.{1} × WithTrivialAction G PUnit.{1} ≃ₜ
    WithTrivialAction G PUnit.{1} := Homeomorph.prodUnique _ _
  obtain ⟨μ⟩ := D.nonempty_pairing σ κ hT hd hθ' (f := EquivariantMap.fst) (e := e)
    (fun _ _ => rfl) fun _ => rfl
  let U : G → unitary (K →L[ℂ] K) := fun h => θ (π h⁻¹, 1)
  have hU : IsStrongOn U univ := hθs (fun h => π h⁻¹) (fun _ => 1) univ
    (fun v => ((hπ v).comp continuous_inv).continuousOn) (isStrongOn_const 1 _)
  have hV : ∀ g, O U * θ' (π g, R g) = θ' (1, R g) * O U := fun g => by
    have h := hO θ' hθ' U hU
    have hg : (fun h => θ (1, 1) * U h * θ (π g, 1)) = fun h => U (g⁻¹ * h) := funext fun h => by
      simp only [U]
      rw [Prod.mk_one_one, map_one, one_mul, ← map_mul, Prod.mk_mul_mk, mul_one, ← map_mul,
        mul_inv_rev, inv_inv]
    rw [h.2 g, ← hg, h.1, Prod.mk_one_one, map_one, one_mul, mul_assoc, ← map_mul, Prod.mk_mul_mk,
      mul_one, one_mul]
  obtain ⟨F, hF⟩ := exists_isBundleMap_of_intertwiner (D.twisting σ κ e fun _ _ => rfl) κ'
    (q := D.triple σ κ p q Frame.one) (π := fun g => θ' (π g, R g)) (fun g => by
      rw [UnitaryProduct.smul_triple, hp, hq, D.triple_act, Frame.one_conj]
      rfl) hq' hV id
  exact ⟨μ.mapTarget hF fun _ => rfl⟩

/-- A twisting of a point **absorbs** all others with the same fibre. -/
def IsAbsorbing {Q : Type} [TopologicalSpace Q] [MulAction G Q]
    (κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q) : Prop :=
  ∀ {Q₀ : Type} [TopologicalSpace Q₀] [MulAction G Q₀]
    (σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀),
    Nonempty (Pairing σ κ κ EquivariantMap.fst)

/-- **Absorbing twistings of the point exist.** -/
theorem exists_isAbsorbing (hK : ¬ FiniteDimensional ℂ K) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction G Q)
      (κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q), IsAbsorbing κ := by
  obtain ⟨Q, _, _, κ, Q', _, _, κ', h⟩ := exists_absorbedPoint (G := G) hK
  refine ⟨Q', _, _, κ', fun {Q₀} _ _ σ => ?_⟩
  obtain ⟨μ⟩ := h σ
  obtain ⟨ν⟩ := h κ'
  obtain ⟨μ'⟩ := h κ
  obtain ⟨ν', -⟩ := Pairing.exists_isAssociated μ ν μ' (g' := EquivariantMap.fst)
    (Homeomorph.prodUnique _ _).isHomeomorph fun _ _ _ => rfl
  exact ⟨ν'⟩

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] [SimplyConnectedSpace G]
  [LocallyPathConnectedSpace G] in
/-- **A twisting of a group multiplied by an absorbing twisting of the point is multiplicative** if
its exterior square, so multiplied, is the pull-back along the multiplication. -/
theorem nonempty_multiplicationIso_of_pairing {Q P P' A : Type} [TopologicalSpace Q] [MulAction G Q]
    [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
    [TopologicalSpace A] [MulAction G A]
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q} (hκ : IsAbsorbing κ)
    {τ : CompactOperatorBundle G (Conjugation G) K P}
    {τ' : CompactOperatorBundle G (Conjugation G) K P'} (ν : Pairing τ κ τ' EquivariantMap.fst)
    {α : CompactOperatorBundle G (Conjugation G × Conjugation G) K A}
    (ω : Pairing τ τ α (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G _ _))
    {m : EquivariantMap G ((Conjugation G × Conjugation G) × WithTrivialAction G PUnit.{1})
      (Conjugation G)} (hm : ∀ x, m.1 x = Conjugation.mulMap.1 x.1) (χ : Pairing α κ τ' m) :
    Nonempty (MultiplicationIso τ') := by
  have hX : IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (Conjugation G × WithTrivialAction G PUnit.{1}) (Conjugation G)).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  let snd : EquivariantMap G (WithTrivialAction G PUnit.{1} × Conjugation G) (Conjugation G) :=
    ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩
  have hsnd : IsHomeomorph snd.1 := (Homeomorph.uniqueProd _ _).isHomeomorph
  obtain ⟨κκ⟩ := hκ κ
  obtain ⟨ν₁, -⟩ := Pairing.exists_isAssociated ω χ ν (g' := Conjugation.mulMap) hX
    fun x y z => (hm ((x, y), z)).symm
  let νs : Pairing κ τ τ' snd := ν.exchange fun _ _ => rfl
  obtain ⟨ξ, -⟩ := Pairing.exists_isAssociated κκ νs νs (g' := snd) hsnd fun _ _ _ => rfl
  obtain ⟨ν₂, -⟩ := Pairing.exists_isAssociated
    (ν₁.exchange (f' := EquivariantMap.flip Conjugation.mulMap) fun _ _ => rfl)
    (ξ.exchange (f' := EquivariantMap.fst) fun _ _ => rfl) ν
    (g' := EquivariantMap.flip Conjugation.mulMap) hX fun _ _ _ => rfl
  exact ⟨ν₂.exchange fun _ _ => rfl⟩

/-- **The exterior square of a twisting of a group** and its pull-back along the multiplication
become isomorphic after multiplication with one twisting of the point. -/
theorem exists_squareMultiple {P : Type} [TopologicalSpace P] [MulAction G P]
    (hK : ¬ FiniteDimensional ℂ K) (τ : CompactOperatorBundle G (Conjugation G) K P)
    (i : EquivariantMap G (Conjugation G × Conjugation G) (Conjugation G × Conjugation G))
    (hi : ∀ x, i.1 x = x) :
    ∃ (A : Type) (_ : TopologicalSpace A) (_ : MulAction G A)
      (α : CompactOperatorBundle G (Conjugation G × Conjugation G) K A) (_ : Pairing τ τ α i)
      (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction G Q)
      (σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q)
      (B : Type) (_ : TopologicalSpace B) (_ : MulAction G B)
      (β : CompactOperatorBundle G (Conjugation G × Conjugation G) K B)
      (_ : Pairing α σ β EquivariantMap.fst),
      Nonempty (Pairing (τ.pullback Conjugation.mulMap) σ β EquivariantMap.fst) := by
  have : CompactSpace (Conjugation G) := inferInstanceAs (CompactSpace G)
  have : SimplyConnectedSpace (Conjugation G) := inferInstanceAs (SimplyConnectedSpace G)
  have : LocallyPathConnectedSpace (Conjugation G) := inferInstanceAs (LocallyPathConnectedSpace G)
  have : SecondCountableTopology (Conjugation G) := inferInstanceAs (SecondCountableTopology G)
  have : SimplyConnectedSpace (Conjugation G × Conjugation G) := SimplyConnectedSpace.prod
  have : SimplyConnectedSpace (G × G) := SimplyConnectedSpace.prod
  have hih : IsHomeomorph i.1 := by
    rw [show ⇑i.1 = id from funext hi]
    exact IsHomeomorph.id
  obtain ⟨T, hT, hd⟩ := exists_tensor_self hK
  obtain ⟨A, _, _, α, ⟨ω⟩⟩ := exists_pairing_of_tensor τ τ hT hd i hih
  obtain ⟨θ, hθ, hθp, hθs⟩ := exists_tensorUnitary ω.inner_tensor ω.dense_tensor
  obtain ⟨ι, _, U, sc, D₀, hU, hUcov, hsc, hscp, hmove⟩ := exists_frameOperators τ
  obtain ⟨J, _, W, π, β, hW, hWcov, hWU, hβ, hβc⟩ :=
    AngleCocycle.exists_multiplicative_primitive (G := G) hU hUcov D₀.isCocycle₂
  let V : J → Set (Conjugation G × Conjugation G) := W
  have hV₁ : ∀ k, ∀ x ∈ V k, x.1 ∈ U (π k).1 := fun k x hx => (hWU k hx).1
  have hV₂ : ∀ k, ∀ x ∈ V k, x.2 ∈ U (π k).2.1 := fun k x hx => (hWU k hx).2.1
  have hV₃ : ∀ k, ∀ x ∈ V k, Conjugation.mulMap.1 x ∈ U (π k).2.2 := fun k x hx => (hWU k hx).2.2
  let pr : Fin 2 → EquivariantMap G (Conjugation G × Conjugation G) (Conjugation G) :=
    ![EquivariantMap.fst, ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩]
  let D₁ := D₀.family (J := Fin 2)
    (θ.comp ((Pi.evalMonoidHom _ (0 : Fin 2)).prod (Pi.evalMonoidHom _ (1 : Fin 2))))
    (fun e u => by simp [hθp, Fin.sum_univ_two]) (fun u s h => hθs _ _ s (h 0) (h 1)) pr
    (fun k => ![(π k).1, (π k).2.1]) (A' := V) fun k x hx => Fin.forall_fin_two.2
      ⟨hV₁ k x hx, hV₂ k x hx⟩
  let D₂ := D₀.family (J := Unit) (Pi.evalMonoidHom _ ()) (fun e u => by simp) (fun u s h => h ())
    (fun _ => Conjugation.mulMap) (fun k _ => (π k).2.2) (A' := V) fun k x hx _ => hV₃ k x hx
  have hD : AngleCocycle.IsTrivial₂ V fun a b d x => D₁.cocycle a b d x - D₂.cocycle a b d x := by
    refine ⟨fun a b x => -β a b x, fun a b => (hβ a b).neg, fun a b d x hx => ?_⟩
    have h : β a b x + β b d x + (D₀.cocycle (π a).1 (π b).1 (π d).1 x.1 +
        D₀.cocycle (π a).2.1 (π b).2.1 (π d).2.1 x.2 -
        D₀.cocycle (π a).2.2 (π b).2.2 (π d).2.2 (Conjugation.mulMap.1 x)) = β a d x :=
      hβc a b d x hx
    have h₁ : D₁.cocycle a b d x = D₀.cocycle (π a).1 (π b).1 (π d).1 x.1 +
        D₀.cocycle (π a).2.1 (π b).2.1 (π d).2.1 x.2 := Fin.sum_univ_two _
    have h₂ : D₂.cocycle a b d x = D₀.cocycle (π a).2.2 (π b).2.2 (π d).2.2
        (Conjugation.mulMap.1 x) := by simp [D₂, FrameOperators.family]
    dsimp only
    rw [h₁, h₂]
    linear_combination (norm := abel) h
  choose t ht htc ht' using fun k : J =>
    exists_pullbackSection τ Conjugation.mulMap (hsc (π k).2.2) (hscp (π k).2.2)
  have hline : AngleCocycle.HasTrivialLineBundles (G × (Conjugation G × Conjugation G)) :=
    (AngleCocycle.hasTrivialLineBundles_group.prod (AngleCocycle.HasTrivialLineBundles.prod (Y := G)
      (V := G) AngleCocycle.hasTrivialLineBundles_group AngleCocycle.hasTrivialLineBundles_group) :
        AngleCocycle.HasTrivialLineBundles (G × (G × G)))
  let s : J → Conjugation G × Conjugation G → A := fun k x =>
    ω.frame (sc (π k).1 x.1) (sc (π k).2.1 x.2)
  have hs : ∀ k, ContinuousOn (s k) (V k) := fun k => ω.continuous_frame.comp_continuousOn
    (((hsc _).comp continuousOn_fst (hV₁ k)).prodMk ((hsc _).comp continuousOn_snd (hV₂ k)))
  have hs' : ∀ k, ∀ x ∈ V k, α.proj (s k x) = x := fun k x hx => by
    rw [ω.proj_frame, hscp _ _ (hV₁ k x hx), hscp _ _ (hV₂ k x hx), hi]
  have hs'' : ∀ a b g, ∀ x ∈ V a, g • x ∈ V b →
      α.act (s b (g • x)) (D₁.move a b g x) = g • s a x := fun a b g x ha hb => by
    have h₁ := hmove (π a).1 (π b).1 g x.1 (hV₁ a x ha) (hV₁ b _ hb)
    have h₂ := hmove (π a).2.1 (π b).2.1 g x.2 (hV₂ a x ha) (hV₂ b _ hb)
    obtain ⟨w, hw, h⟩ := ω.exists_frame_act (sc (π b).1 (g • x.1)) (sc (π b).2.1 (g • x.2))
      (D₀.move (π a).1 (π b).1 g x.1) (D₀.move (π a).2.1 (π b).2.1 g x.2)
    rw [h₁, h₂, ω.frame_smul] at h
    refine Eq.trans (congrArg (α.act _) (Subtype.ext (ω.ext_of_tensor fun v v' => ?_))) h.symm
    rw [hw, mul_apply_eq_comp, ω.right_tensor, ω.left_tensor]
    exact hθ _ _ v v'
  have ht'' : ∀ a b g, ∀ x ∈ V a, g • x ∈ V b →
      (τ.pullback Conjugation.mulMap).act (t b (g • x)) (D₂.move a b g x) = g • t a x :=
    fun a b g x ha hb => by
      refine Subtype.ext (Prod.ext ((ht b (g • x)).trans (congrArg (g • ·) (ht a x).symm)) ?_)
      change τ.act (t b (g • x)).1.2 (D₀.move _ _ g (Conjugation.mulMap.1 x)) = g • (t a x).1.2
      rw [ht' _ _ (hV₃ a x ha), ht' _ _ (hV₃ b _ hb), Conjugation.mulMap.2]
      exact hmove _ _ g _ (hV₃ a x ha) (Conjugation.mulMap.2 g x ▸ hV₃ b _ hb)
  obtain ⟨Q, _, _, σ, B₁, _, _, α', μ₁, B₂, _, _, β', μ₂, F, hF⟩ := exists_isBundleMap_of_frames hK
    hline (x₀ := (Conjugation.mk (1 : G), Conjugation.mk (1 : G)))
    (fun g => Prod.ext (Conjugation.smul_one_mk g) (Conjugation.smul_one_mk g)) α
    (τ.pullback Conjugation.mulMap) hW hWcov D₁ D₂ hD hs hs' hs'' (fun k => (htc k).mono (hV₃ k))
    (fun k x _ => ht k x) ht''
  exact ⟨A, _, _, α, ω, Q, _, _, σ, B₂, _, _, β', μ₁.mapTarget hF fun _ => rfl, ⟨μ₂⟩⟩

/-- **The product of a twisting of a group with an absorbing twisting of the point is
multiplicative.** -/
theorem IsAbsorbing.nonempty_multiplicationIso {Q P P' : Type} [TopologicalSpace Q] [MulAction G Q]
    [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q} (hκ : IsAbsorbing κ)
    (hK : ¬ FiniteDimensional ℂ K) {τ : CompactOperatorBundle G (Conjugation G) K P}
    {τ' : CompactOperatorBundle G (Conjugation G) K P'} (ν : Pairing τ κ τ' EquivariantMap.fst) :
    Nonempty (MultiplicationIso τ') := by
  have hX : IsHomeomorph (EquivariantMap.fst : EquivariantMap G
      ((Conjugation G × Conjugation G) × WithTrivialAction G PUnit.{1}) _).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  have hY : IsHomeomorph (EquivariantMap.fst : EquivariantMap G
      (WithTrivialAction G PUnit.{1} × WithTrivialAction G PUnit.{1}) _).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  let m : EquivariantMap G ((Conjugation G × Conjugation G) × WithTrivialAction G PUnit.{1})
    (Conjugation G) := ⟨Conjugation.mulMap.1.comp ⟨Prod.fst, continuous_fst⟩,
      fun g x => Conjugation.mulMap.2 g x.1⟩
  obtain ⟨A, _, _, α, ω, Q₀, _, _, σ, B, _, _, β, μ, ⟨μ'⟩⟩ := exists_squareMultiple hK τ
    ⟨ContinuousMap.id _, fun _ _ => rfl⟩ fun _ => rfl
  obtain ⟨T, hT, hd⟩ := exists_tensor_self hK
  obtain ⟨E, _, _, ε, ⟨ξ⟩⟩ := exists_pairing_of_tensor β κ hT hd EquivariantMap.fst hX
  obtain ⟨s⟩ := hκ σ
  obtain ⟨e, -⟩ := Pairing.exists_isAssociated μ ξ s (g' := EquivariantMap.fst) hY fun _ _ _ => rfl
  obtain ⟨e', -⟩ := Pairing.exists_isAssociated μ' ξ s (g' := EquivariantMap.fst) hY
    fun _ _ _ => rfl
  obtain ⟨n, hn⟩ := ((ν.comap Conjugation.mulMap).mapTarget (f' := m) (F := fun p => p.1.2)
    (h := Conjugation.mulMap.1) (τ' := τ') ⟨continuous_snd.comp continuous_subtype_val,
      fun p => p.2.symm, fun _ _ => rfl, fun _ _ => rfl⟩ fun _ => rfl).exists_tensor_eq
    e'.inner_tensor e'.dense_tensor
  obtain ⟨F, hF, -⟩ := e'.exists_isBundleMap n hX hn (h := Conjugation.mulMap.1) fun _ => rfl
  exact nonempty_multiplicationIso_of_pairing hκ ν ω (m := m) (fun _ => rfl)
    (e.mapTarget hF fun _ => rfl)

end Supplements
