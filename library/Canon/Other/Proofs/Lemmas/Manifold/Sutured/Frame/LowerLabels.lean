import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EdgeCircleMap
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ChildRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.ScaffoldExists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SplittingCuts
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.EdgeLift
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.TietzeExtension

/-!
# Children of a sorted cut have lower labels

Let a cut of a piece be sorted at the cores of a frame and let disc cuts of a child leave it off
the discs of the sorting. A scaffold of the child over these cuts has its stages in parts of the
cut at cores of the frame, so they move into these cores. A stage that is alone at a core where
something is kept is a shrunk copy of the label there, and the others step to the labels. As at
some core nothing is kept, the labels of the child are lower.

## Main results

* `Canon.Sutured.Frame.exists_retraction`
* `Canon.Sutured.Frame.exists_moved_stage`
* `Canon.Sutured.Frame.exists_lowerLabels_of_cuts`
* `Canon.Sutured.Frame.exists_lowerLabels`
* `Canon.Sutured.Frame.exists_lower_of_sorts`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A core retracts to its part in the piece, as the mouth is a disc. -/
theorem Frame.exists_retraction [NormalSpace N] (F : Frame O P) (i : Fin F.card) :
    ∃ ρ : N → N, ContinuousOn ρ {x | 0 ≤ F.core i x} ∧
      MapsTo ρ {x | 0 ≤ F.core i x} {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} ∧
      ∀ x, 0 ≤ P.height x → ρ x = x := by
  classical
  have hh := P.continuous_height
  have hk := (F.isStage i).isCompactSide.contMDiff.continuous
  set M := {x | P.height x = 0 ∧ 0 ≤ F.core i x}
  have hM : IsClosed M := (isClosed_eq hh continuous_const).inter (isClosed_le continuous_const hk)
  obtain ⟨f⟩ := F.mouth i
  obtain ⟨T, hT⟩ := (⟨fun x : M => (f x : ℂ),
    continuous_subtype_val.comp f.continuous⟩ : C(M, ℂ)).exists_restrict_eq hM
  let d : N → M := fun x => f.symm ⟨_, Chartwise.discRetraction_mem (T x)⟩
  have hd : ∀ x (hx : x ∈ M), (d x : N) = x := fun x hx => by
    have h1 : T x = (f ⟨x, hx⟩ : ℂ) := DFunLike.congr_fun hT ⟨x, hx⟩
    simp only [d, h1, Chartwise.discRetraction_of_mem (f ⟨x, hx⟩).2, Subtype.coe_eta,
      f.symm_apply_apply]
  have hdc : Continuous d := f.symm.continuous.comp
    ((Chartwise.continuous_discRetraction.comp T.continuous).subtype_mk _)
  let ρ : N → N := fun x => if 0 ≤ P.height x then x else d x
  refine ⟨ρ, ?_, fun x hx => ?_, fun x hx => if_pos hx⟩
  · have h2 : ContinuousOn ρ ({x | 0 ≤ F.core i x} ∩ {x | P.height x ≤ 0}) :=
      (continuous_subtype_val.comp hdc).continuousOn.congr fun x hx => by
        rcases (show P.height x ≤ 0 from hx.2).lt_or_eq with hlt | heq
        · exact if_neg hlt.not_ge
        · exact (if_pos heq.ge).trans (hd x ⟨heq, hx.1⟩).symm
    have h1 : ContinuousOn ρ ({x | 0 ≤ F.core i x} ∩ {x | 0 ≤ P.height x}) :=
      continuousOn_id.congr fun x hx => if_pos hx.2
    refine (h1.union_of_isClosed h2
      ((isClosed_le continuous_const hk).inter (isClosed_le continuous_const hh))
      ((isClosed_le continuous_const hk).inter (isClosed_le hh continuous_const))).mono
      fun x hx => ?_
    exact (le_total 0 (P.height x)).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
  · by_cases hx0 : 0 ≤ P.height x
    · simp only [ρ, if_pos hx0]
      exact ⟨hx0, hx⟩
    · simp only [ρ, if_neg hx0]
      exact ⟨(d x).2.1.ge, (d x).2.2⟩

variable [SimplyConnectedSpace N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A stage of the side into which discs retreat from the piece, moved into a core by a
diffeomorphism homotopic to the identity in the piece, goes to a stage `k ∘ Θ.symm` in the
label: a class of the piece that dies on it and lives on the core gives a step, and when all its
classes come from the piece it is a shrunk copy of the label. -/
theorem Frame.exists_moved_stage (F : Frame O P) (i : Fin F.card) {k : N → ℝ}
    (hk : Chartwise.IsStage {x | 0 ≤ k x} k) (hsub : {x | 0 ≤ k x} ⊆ P.side)
    (hr : Chartwise.DiscsRetreat P.side {x | 0 ≤ k x}) {G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hG : G '' {x | 0 ≤ k x} ⊆ {x | 0 < P.height x ∧ 0 < F.core i x}) {H : ℝ × N → N}
    (hHc : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ P.side))
    (hHm : MapsTo H (Icc (0 : ℝ) 1 ×ˢ P.side) P.side)
    (hH : ∀ x ∈ P.side, H (0, x) = x ∧ H (1, x) = G x) :
    ∃ Θ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Chartwise.IsStage O (k ∘ Θ.symm) ∧
      {x | 0 < k (Θ.symm x)} ⊆ {x | 0 < F.label i x} ∧
      (∀ g : N → Circle, ContinuousOn g P.side → HasLiftOn g {x | 0 ≤ k x} →
        ¬ HasLiftOn g {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} →
          CoreStep O (k ∘ Θ.symm) (F.label i)) ∧
      (∀ g : N → Circle, ContinuousOn g P.side →
        HasLiftOn g {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} → HasLiftOn g {x | 0 ≤ k x}) ∧
      ((∀ g : N → Circle, ContinuousOn g {x | 0 ≤ k x} → ∃ g' : N → Circle,
          ContinuousOn g' P.side ∧ HasLiftOn (fun x => g' x / g x) {x | 0 ≤ k x}) →
        IsShrunkCore (k ∘ Θ.symm) (F.label i)) := by
  have := Manifold.metrizableSpace (𝓡 3) N
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨ρ, hρc, hρm, hρfix⟩ := F.exists_retraction i
  obtain ⟨GF, hstage, hshrunk, hpos⟩ := F.isShrunk i
  set A := {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}
  set K := {x | 0 ≤ k x}
  have hGA : G '' K ⊆ A := fun x hx => ⟨(hG hx).1.le, (hG hx).2.le⟩
  have hliftG : ∀ {g : N → Circle}, ContinuousOn g P.side →
      HasLiftOn (fun x => g (G x) / g x) K := fun {g} hg =>
    ((hasLiftOn_div_of_homotopy hg hHc hHm fun x hx => (hH x hx).1).congr
      fun x hx => show g (H (1, x)) / g x = g (G x) / g x by rw [(hH x hx).2]).mono hsub
  -- a class with a lift on the core has one on the stage
  have hback : ∀ g : N → Circle, ContinuousOn g P.side → HasLiftOn g A → HasLiftOn g K :=
    fun g hg hl => by
      obtain ⟨θ, hθ, hθg⟩ := (hl.mono hGA).comp_mapsTo G.continuous.continuousOn (mapsTo_image G K)
      obtain ⟨φ, hφ, hφg⟩ := hliftG hg
      exact ⟨fun x => θ x - φ x, hθ.sub hφ, fun x hx => by
        rw [Circle.exp_sub, hθg x hx, hφg x hx, div_div_cancel]⟩
  -- discs retreat from the core into the moved stage
  have hrA : Chartwise.DiscsRetreat {x | 0 ≤ F.core i x} A := .of_retraction
    ⟨fun x => ⟨ρ x, hρm x.2⟩,
      (hρc.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _⟩
    fun a ha => hρfix _ ha.1
  have hrK : Chartwise.DiscsRetreat A (G '' K) := .of_nullhomotopic fun γ γ' he hnull => by
    let e : K ≃ₜ G '' K := G.toHomeomorph.image K
    let γ₀ : C(Circle, K) := (e.symm : C(G '' K, K)).comp γ
    have hG₀ : ∀ z, G (γ₀ z : N) = γ z := fun z => congrArg Subtype.val (e.apply_symm_apply (γ z))
    let ι : C(A, P.side) := ⟨Set.inclusion fun x hx => hx.1, continuous_inclusion _⟩
    let γP : C(Circle, P.side) := ⟨fun z => ⟨γ₀ z, hsub (γ₀ z).2⟩, by fun_prop⟩
    have hhom : γP.Homotopic (ι.comp γ') := ⟨{
      toFun := fun q => ⟨H (q.1, γ₀ q.2), hHm ⟨q.1.2, hsub (γ₀ q.2).2⟩⟩
      continuous_toFun := (hHc.comp_continuous (by fun_prop)
        fun q => ⟨q.1.2, hsub (γ₀ q.2).2⟩).subtype_mk _
      map_zero_left := fun z => Subtype.ext (hH _ (hsub (γ₀ z).2)).1
      map_one_left := fun z => Subtype.ext
        ((hH _ (hsub (γ₀ z).2)).2.trans ((hG₀ z).trans (he z))) }⟩
    obtain ⟨a, ha⟩ := hnull.comp_right ι
    obtain ⟨b, hb⟩ := (hr.nullhomotopic γ₀ γP (fun z => rfl) ⟨a, hhom.trans ha⟩).comp_right
      (e : C(K, G '' K))
    refine ⟨b, ?_⟩
    rwa [show (e : C(K, G '' K)).comp γ₀ = γ from ContinuousMap.ext fun z =>
      e.apply_symm_apply (γ z)] at hb
  -- the stage in the label
  let Θ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N := G.trans GF.symm
  have hΘ : ∀ x, G (Θ.symm x) = GF x := fun x => G.apply_symm_apply (GF x)
  have hyA : ∀ x, 0 ≤ k (Θ.symm x) → GF x ∈ G '' K := fun x hx => ⟨_, hx, hΘ x⟩
  have hyK : {x | 0 ≤ k (Θ.symm x)} = GF.toHomeomorph ⁻¹' (G '' K) := Set.ext fun x =>
    ⟨hyA x, fun ⟨z, hz, hzx⟩ => by
      show 0 ≤ k (Θ.symm x)
      rwa [show Θ.symm x = z from G.injective ((hΘ x).trans hzx.symm)]⟩
  have hin : {x | 0 ≤ k (Θ.symm x)} ⊆ {x | 0 < F.core i (GF x)} := fun x hx =>
    (hG (hyA x hx)).2
  have hyO : Chartwise.IsStage O (k ∘ Θ.symm) :=
    { (hk.image Θ).self with
      subset := hin.trans (fun x hx => hstage.subset (show 0 ≤ F.core i (GF x) from hx.le))
      discsRetreat := hstage.discsRetreat.trans (show Chartwise.DiscsRetreat
          (GF.toHomeomorph ⁻¹' {x | 0 ≤ F.core i x}) {x | 0 ≤ k (Θ.symm x)} from
        hyK ▸ ((hrA.trans hrK hGA).preimage GF.toHomeomorph))
        (hin.trans fun x hx => (show 0 < F.core i (GF x) from hx).le) }
  have hposy : {x | 0 < k (Θ.symm x)} ⊆ {x | 0 < F.label i x} := fun x hx =>
    hpos (hin (show 0 ≤ k (Θ.symm x) from hx.le))
  -- classes of the piece on the core carried to the shrunk copy
  have hcarry : ∀ {g : N → Circle}, ContinuousOn g P.side →
      ContinuousOn (fun x => g (ρ (GF x))) {x | 0 ≤ F.core i (GF x)} := fun {g} hg =>
    (hg.comp hρc fun x hx => (hρm hx).1).comp GF.continuous.continuousOn fun x hx => hx
  have hedge : ∀ (f : N → ℝ), Continuous f → ∀ g : N → Circle, ContinuousOn g {x | 0 ≤ f x} →
      HasLiftOn g {x | f x = 0} → HasLiftOn g {x | 0 ≤ f x} :=
    fun f hf g hg hl => hl.side_of_edge hf hg
  refine ⟨Θ, hyO, hposy, fun g hg hl hno => ?_, hback, fun hcls => ?_⟩
  · refine CoreStep.of_shrunk
      ⟨hyO, hstage, hin, fun x => g (ρ (GF x)), hcarry hg, ?_, fun hl' => ?_⟩ hshrunk
      (F.isStage_label i) hpos (hedge _ (F.isStage_label i).isCompactSide.contMDiff.continuous)
    · obtain ⟨θ, hθ, hθg⟩ := hl
      obtain ⟨φ, hφ, hφg⟩ := hliftG hg
      have hm : MapsTo Θ.symm {x | 0 ≤ k (Θ.symm x)} K := fun x hx => hx
      refine ⟨fun x => φ (Θ.symm x) + θ (Θ.symm x), (hφ.comp Θ.symm.continuous.continuousOn hm).add
        (hθ.comp Θ.symm.continuous.continuousOn hm), fun x hx => ?_⟩
      rw [Circle.exp_add, hφg _ hx, hθg _ hx, div_mul_cancel, hΘ]
      exact congrArg g (hρfix _ (hGA (hyA x hx)).1).symm
    · obtain ⟨θ, hθ, hθg⟩ := hedge (fun x => F.core i (GF x))
        hstage.isCompactSide.contMDiff.continuous _ (hcarry hg) hl'
      refine hno ⟨θ ∘ GF.symm, hθ.comp GF.symm.continuous.continuousOn fun x hx => ?_,
        fun x hx => ?_⟩
      · show 0 ≤ F.core i (GF (GF.symm x))
        rw [GF.apply_symm_apply]
        exact hx.2
      · refine (hθg (GF.symm x) (show 0 ≤ F.core i (GF (GF.symm x)) from ?_)).trans ?_
        · rw [GF.apply_symm_apply]
          exact hx.2
        · show g (ρ (GF (GF.symm x))) = g x
          rw [GF.apply_symm_apply, hρfix x hx.1]
  · refine ⟨hin.trans fun x hx => hshrunk.1 (show 0 ≤ F.core i (GF x) from hx.le), fun g hg => ?_⟩
    obtain ⟨g', hg', hl'⟩ := hcls (fun z => g (Θ z))
      (hg.comp Θ.continuous.continuousOn fun z hz => show 0 ≤ k (Θ.symm (Θ z)) by
        rwa [Θ.symm_apply_apply])
    obtain ⟨L, hL, hLl⟩ := hshrunk.2 _ (hcarry hg')
    refine ⟨L, hL, ((hLl.mono fun x hx => show 0 ≤ F.core i (GF x) from (hin hx).le).mul
      (((hliftG hg').mul hl').comp_mapsTo Θ.symm.continuous.continuousOn
        fun x hx => hx)).congr fun x hx => ?_⟩
    show L x / g' (ρ (GF x)) * (g' (G (Θ.symm x)) / g' (Θ.symm x) *
      (g' (Θ.symm x) / g (Θ (Θ.symm x)))) = L x / g x
    rw [hρfix _ (hGA (hyA x hx)).1, hΘ, Θ.apply_symm_apply, div_mul_div_cancel, div_mul_div_cancel]

/-- When disc cuts of a child leave it off the discs of a sorting of the cut, the child has a
frame with lower labels. -/
theorem Frame.exists_lowerLabels_of_cuts (o : ManifoldOrientation (𝓡 3) N) (F : Frame O P)
    {φ ψ : N → ℂ} {ε : ℝ} {P' : Piece N} (hc : P.IsChildOfWidth φ ε P') (htaut : P'.IsTaut)
    (hsut : P'.sutures.Nonempty) (hE : IsConnected P'.edge)
    (hretreat : Chartwise.DiscsRetreat P.side P'.side) (hsort : F.Sorts φ ψ ε) {l : N → ℝ}
    (hcuts : Relation.ReflTransGen Chartwise.IsDiscCut P'.height l)
    (hl : ∀ x, 0 ≤ l x → x ∈ P'.side ∧ ψ x ≠ 1) :
    ∃ F' : Frame O P', CoreFamilyLT O (Finset.univ.val.map F'.label)
      (Finset.univ.val.map F.label) := by
  classical
  have := Manifold.metrizableSpace (𝓡 3) N
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hh := P'.isCompactSide
  obtain ⟨p, hp⟩ := hsut
  have hne : ∃ b, P'.height b < 0 := by
    by_contra! hall
    exact hh.ne_univ_of_zero hp.1 (eq_univ_of_forall hall)
  have hout : IsPreconnected {x | P'.height x < 0} :=
    hh.isPreconnected_neg_of_nonpos <| isPreconnected_of_isClosed_of_union_eq_univ
      (isClosed_le P'.continuous_height continuous_const) P'.isCompact_side.isClosed
      (eq_univ_of_forall fun y => le_total (P'.height y) 0)
      ((show P'.edge = {y | P'.height y ≤ 0} ∩ P'.side from Set.ext fun y =>
        ⟨fun h => ⟨h.le, h.ge⟩, fun h => h.1.antisymm h.2⟩) ▸ hE.2)
  obtain ⟨S, k, ho, hkl⟩ := exists_scaffold_over o hh htaut.spheresBoundBalls hout hne hcuts
  obtain ⟨x₀, hx₀, hside⟩ := hc.2.1
  set X := {y | 0 ≤ P.cutHeight φ ε y ∧ ψ y ≠ 1}
  have hP' : P'.side ⊆ {y | 0 ≤ P.cutHeight φ ε y} :=
    hside.le.trans (connectedComponentIn_subset _ _)
  have hkX : ∀ a, {x | 0 ≤ k a x} ⊆ X := fun a x hx =>
    ⟨hP' (hl x (hkl a hx)).1, (hl x (hkl a hx)).2⟩
  have hk' : ∀ a, {x | 0 ≤ k a x} ⊆ P'.side := fun a x hx => (hl x (hkl a hx)).1
  have hcutP : {y | 0 ≤ P.cutHeight φ ε y} ⊆ P.side := fun y hy => by
    by_contra hlt
    have h1 : 0 ≤ Piece.cutGauge φ y * P.height y - ε := hy
    have h2 : Piece.cutGauge φ y * P.height y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (not_le.1 hlt).le
    linarith [hc.1.1]
  choose x hx using fun a => (ho.isStage a).isConnected.nonempty
  let C : Fin S.card → Set N := fun a => connectedComponentIn X (x a)
  have hkC : ∀ a, {y | 0 ≤ k a y} ⊆ C a := fun a =>
    (ho.isStage a).isConnected.isPreconnected.subset_connectedComponentIn (hx a) (hkX a)
  have hCP' : ∀ a, C a ⊆ P'.side := fun a y hy => by
    rw [hside, connectedComponentIn_eq (hside.le (hk' a (hx a)))]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (hkX a (hx a)))
      ((connectedComponentIn_subset _ _).trans fun z hz => hz.1) hy
  have hr : ∀ a, Chartwise.DiscsRetreat P.side {y | 0 ≤ k a y} := fun a =>
    hretreat.trans (ho.discsRetreat a) (ho.subset a)
  obtain ⟨keep, ⟨i₀, hi₀⟩, hkeep⟩ := hsort
  have hat : ∀ a, ∃ i, F.MovesInto i (C a) ∧ (keep i = ∅ ∧ F.IsLoweredOn i (C a) ∨
      keep i = C a ∧ ∀ g : N → Circle, ContinuousOn g (C a) → ∀ X ⊆ C a, IsCompact X →
        ∃ g' : N → Circle, ContinuousOn g' P.side ∧ HasLiftOn (fun y => g' y / g y) X) :=
    fun a => (hkeep (x a) (hkX a (hx a))).resolve_left fun hf =>
      hf (k a) (ho.isStage a) (hkC a) (hr a)
  choose i hmove halt using hat
  choose G H hG hHc hHm hH using fun a =>
    hmove a _ (hkC a) (ho.isStage a).isCompactSide.isCompact
  choose Θ hyO hypos hstep hback hshrunk using fun a => F.exists_moved_stage (i a) (ho.isStage a)
    ((hk' a).trans (hP'.trans hcutP)) (hr a) (hG a) (hHc a) (hHm a) (hH a)
  let y : Fin S.card → N → ℝ := fun a => k a ∘ (Θ a).symm
  have hkept : ∀ a, (keep (i a)).Nonempty → keep (i a) = C a ∧ ∀ g : N → Circle,
      ContinuousOn g (C a) → ∀ X ⊆ C a, IsCompact X →
        ∃ g' : N → Circle, ContinuousOn g' P.side ∧ HasLiftOn (fun y => g' y / g y) X :=
    fun a hn => (halt a).resolve_left fun h => hn.ne_empty h.1
  -- classes of the piece from classes on the stages in a kept part
  have hclass : ∀ a, (keep (i a)).Nonempty → ∀ X ⊆ C a, IsCompact X →
      ∀ g : Fin S.card → N → Circle, (∀ b, ContinuousOn (g b) {z | 0 ≤ k b z}) →
        ∃ g' : N → Circle, ContinuousOn g' P.side ∧ ∀ b, {z | 0 ≤ k b z} ⊆ X →
          HasLiftOn (fun z => g' z / g b z) {z | 0 ≤ k b z} := fun a hn Y hY hYc g hg => by
    obtain ⟨g₁, hg₁, hg₁l⟩ := ho.extend g hg
    obtain ⟨g', hg', hg'l⟩ := (hkept a hn).2 g₁ (hg₁.mono (hCP' a)) Y hY hYc
    exact ⟨g', hg', fun b hb => ((hg'l.mono hb).mul (hg₁l b)).congr
      fun z _ => div_mul_div_cancel _ _ _⟩
  let solo : Fin S.card → Prop := fun a => (keep (i a)).Nonempty ∧ ∀ b, i b = i a → b = a
  have hsolo : ∀ a, solo a → IsShrunkCore (y a) (F.label (i a)) := fun a ha =>
    hshrunk a fun g hg => by
    obtain ⟨g', hg', hl'⟩ := hclass a ha.1 _ (hkC a) (ho.isStage a).isCompactSide.isCompact
      (Function.update (fun _ _ => 1) a g) fun b => by
        rcases eq_or_ne b a with rfl | hb
        · simpa using hg
        · simpa [hb] using continuousOn_const
    exact ⟨g', hg', by simpa using hl' a subset_rfl⟩
  have hsteps : ∀ a, ¬ solo a → CoreStep O (y a) (F.label (i a)) := fun a ha => by
    by_cases hn : (keep (i a)).Nonempty
    · obtain ⟨b, hb, hba⟩ : ∃ b, i b = i a ∧ b ≠ a := by
        by_contra hall
        push Not at hall
        exact ha ⟨hn, hall⟩
      have hC : C b = C a :=
        (hkept b (hb ▸ hn)).1.symm.trans ((congrArg keep hb).trans (hkept a hn).1)
      obtain ⟨gb, hgb, hno⟩ := (ho.isStage b).isCompactSide.exists_circleMap_no_lift_edge o
        (ho.isStage b).isConnected (ho.isStage b).nonempty_edge (ho.isStage b).not_sphere
      obtain ⟨g', hg', hl'⟩ := hclass a hn _ (union_subset (hkC a) (hC ▸ hkC b))
        ((ho.isStage a).isCompactSide.isCompact.union (ho.isStage b).isCompactSide.isCompact)
        (Function.update (fun _ _ => 1) b gb) fun c => by
          rcases eq_or_ne c b with rfl | hc'
          · simpa using hgb
          · simpa [hc'] using continuousOn_const
      refine hstep a g' hg' (by simpa [hba.symm] using hl' a subset_union_left) fun hA => hno ?_
      obtain ⟨θ, hθ, hθg⟩ := hback b g' hg' (hb.symm ▸ hA)
      obtain ⟨φ', hφ', hφg⟩ := hl' b subset_union_right
      have he : {z | k b z = 0} ⊆ {z | 0 ≤ k b z} := fun z hz => Eq.ge hz
      refine ⟨fun z => θ z - φ' z, (hθ.mono he).sub (hφ'.mono he), fun z hz => ?_⟩
      rw [Circle.exp_sub, hθg z (he hz), hφg z (he hz), Function.update_self, div_div_cancel]
    · obtain ⟨-, g, hg, hl', hno⟩ := (halt a).resolve_right fun h =>
        hn (h.1 ▸ ⟨x a, mem_connectedComponentIn (hkX a (hx a))⟩)
      exact hstep a g hg (hl'.mono (hkC a)) hno
  -- the frame
  obtain ⟨S', e, Ψ, hcore, hmouth, htr⟩ := S.exists_suturePosition
  let label : Fin S.card → N → ℝ := fun a => if solo a then F.label (i a) else y a
  obtain ⟨F', hF'⟩ := S'.exists_frame (fun b => label (e b))
    (fun b => by dsimp only [label]; split_ifs; exacts [F.isStage_label _, hyO _])
    (fun b => by
      obtain ⟨Φ, hΦ⟩ := ho.image (e b)
      have hy : S'.core b ∘ ((Θ (e b)).symm.trans (Φ.trans Ψ)) = y (e b) := funext fun z => by
        simp [hcore b, hΦ, y]
      refine ⟨(Θ (e b)).symm.trans (Φ.trans Ψ), hy.symm ▸ hyO (e b), ?_⟩
      rw [show {z | 0 < S'.core b (((Θ (e b)).symm.trans (Φ.trans Ψ)) z)} =
        {z | 0 < y (e b) z} from by rw [← hy]; rfl, hy]
      dsimp only [label]
      split_ifs with h
      exacts [⟨hsolo _ h, hypos (e b)⟩, ⟨.refl _, subset_rfl⟩])
    hmouth htr fun f hf hm hi hb =>
      htaut.exists_disc_edge (isOrientableManifold_of_manifoldOrientation o) ⟨p, hp⟩ hf hm hi hb
  refine ⟨F', ?_⟩
  rw [hF', show (fun b => label (e b)) = label ∘ e from rfl, ← Multiset.map_map,
    Multiset.map_univ_val_equiv e]
  set A := Finset.univ.filter solo
  set I := A.image i
  have hinj : Set.InjOn i A := fun a ha b hb hab =>
    ((Finset.mem_filter.1 ha).2.2 b hab.symm).symm
  refine ⟨I.val.map F.label, (Finset.univ.filter fun a => ¬ solo a).val.map y, Iᶜ.val.map F.label,
    fun h0 => ?_, ?_, ?_, fun z hz => ?_⟩
  · have hmem : i₀ ∈ Iᶜ := Finset.mem_compl.2 fun hi => by
      obtain ⟨a, ha, hai⟩ := Finset.mem_image.1 hi
      exact (Finset.mem_filter.1 ha).2.1.ne_empty (hai ▸ hi₀)
    exact Multiset.notMem_zero _ (h0 ▸ Multiset.mem_map_of_mem F.label hmem)
  · rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
    rw [← Multiset.filter_add_not solo Finset.univ.val, Multiset.map_add]
    congr 1 <;> refine Multiset.map_congr rfl fun a ha => ?_
    · exact if_pos (Finset.mem_filter.1 (show a ∈ Finset.univ.filter _ from ha)).2
    · exact if_neg (Finset.mem_filter.1 (show a ∈ Finset.univ.filter _ from ha)).2
  · rw [← Multiset.map_add, ← Finset.disjUnion_val _ _ disjoint_compl_right,
      Finset.disjUnion_eq_union, Finset.union_compl]
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hz
    have ha' : ¬ solo a := (Finset.mem_filter.1 (show a ∈ Finset.univ.filter _ from ha)).2
    refine ⟨_, Multiset.mem_map_of_mem F.label (show i a ∈ Iᶜ from Finset.mem_compl.2 fun hi => ?_),
      .single (hsteps a ha')⟩
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 hi
    exact ha' ((Finset.mem_filter.1 hb).2.2 a hab.symm ▸ (Finset.mem_filter.1 hb).2)

/-- A sheet whose cuts are sorted at small widths, off a disc system that it crosses in arcs, has a
width at which all children have lower labels. -/
theorem Frame.exists_lowerLabels (o : ManifoldOrientation (𝓡 3) N) (F : Frame O P) {φ ψ : N → ℂ}
    (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hE : IsConnected P.edge) (hψ : P.IsDiscSystem ψ)
    (hpos : Piece.IsDiscSystem.IsTransversal P ψ φ) (htaut : ∀ P', P.IsChild φ P' → P'.IsTaut)
    (hsut : ∀ P', P.IsChild φ P' → P'.sutures.Nonempty)
    (hretreat : ∀ P', P.IsChild φ P' → Chartwise.DiscsRetreat P.side P'.side)
    (hsort : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.Sorts φ ψ ε) :
    ∃ ε, P.IsAdmissibleWidth φ ε ∧ ∀ P', P.IsChildOfWidth φ ε P' →
      ∃ F' : Frame O P', CoreFamilyLT O (Finset.univ.val.map F'.label)
        (Finset.univ.val.map F.label) := by
  obtain ⟨η, hη, hsmall⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.1 ((hψ.eventually_exists_cuts hφ hpos).and hsort)
  obtain ⟨ε, hεη, hε⟩ := hφ.exists_isAdmissibleWidth hη
  obtain ⟨hcuts, hs⟩ := hsmall ⟨hε.1, hεη⟩
  refine ⟨ε, hε, fun P' hP' => ?_⟩
  obtain ⟨l, hl, -, hl'⟩ := hcuts P' hP'
  exact F.exists_lowerLabels_of_cuts o hP' (htaut P' ⟨ε, hP'⟩) (hsut P' ⟨ε, hP'⟩)
    (hP'.isConnected_edge hφ hm hE) (hretreat P' ⟨ε, hP'⟩) hs hl hl'

/-- A cutting sheet with an injective open sheet whose cuts are sorted at small widths has a width
at which all children are lower in the measure. -/
theorem Frame.exists_lower_of_sorts (o : ManifoldOrientation (𝓡 3) N) (F : Frame O P)
    {φ ψ : N → ℂ} (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) (hE : IsConnected P.edge)
    (hψ : P.IsDiscSystem ψ) (hpos : Piece.IsDiscSystem.IsTransversal P ψ φ)
    (htaut : ∀ P', P.IsChild φ P' → P'.IsTaut)
    (hsut : ∀ P', P.IsChild φ P' → P'.sutures.Nonempty)
    (hinj : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
      (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
        C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
    (hsort : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.Sorts φ ψ ε) :
    ∃ ε, P.IsAdmissibleWidth φ ε ∧ ∀ P', P.IsChildOfWidth φ ε P' →
      ∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure := by
  obtain ⟨ε, hε, h⟩ := F.exists_lowerLabels o hφ hm hE hψ hpos htaut hsut
    (fun P' hP' => hP'.discsRetreat hφ hinj) hsort
  refine ⟨ε, hε, fun P' hP' => ?_⟩
  obtain ⟨F', hF'⟩ := h P' hP'
  exact ⟨F', Prod.Lex.left _ _ hF'⟩

end Canon.Sutured

end
