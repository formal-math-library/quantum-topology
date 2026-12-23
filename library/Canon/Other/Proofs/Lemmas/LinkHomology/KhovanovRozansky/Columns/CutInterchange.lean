import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.HoleReplacement
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.CarriedTangle
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Interchange
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.PureTransfer

/-!
# Pure maps of a disc and of a hole apart interchange

In four diagrams cut along one arc diagram round a disc, two differ over the disc and two at a
hole. A pure chain map over the disc between one pair gives one between the other pair, the same
holds at the hole, and the two composites differ by the sign of the parities of the maps.

## Main definitions

* `MarkingMatching.MatchesImages`: what is matched in two tangles is matched in the diagrams
  containing them.

## Main results

* `Marking.IsStateMap.hasParities`: how a map of homological degree `0` changes parities;
* `InnerTangle.exists_isPure_carried`: the map of a carried pair of tangles;
* `InnerTangle.comp_eq_smul_comp`: pure maps of two tangles apart interchange up to sign;
* `DiscCut.exists_interchange`: the square of four cut diagrams.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial BarNatan

namespace Marking

variable {b : ℕ} {T T' : VirtualTangleDiagram b} {ν : Marking T} {ν' : Marking T'} {n : ℕ}

/-- The homological degree of a resolution has the parity of its number of wide edges. -/
lemma natCast_height (D : VirtualTangleDiagram b) (s : Finset (Fin D.numCrossings)) :
    (height D s : ZMod 2) = s.card := by
  rw [height, Int.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- A map of parity `p` and homological degree `0` adds `p` to the parity of the row sets and keeps
that of the resolutions. -/
theorem IsStateMap.hasParities {p : ZMod 2} {q : ℤ}
    {φ : ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain}
    (hφ : ν.IsStateMap ν' n p 0 q φ) {a c : ZMod 2} {w : ν.StateChain}
    (hw : ν.HasParities a c w) : ν'.HasParities (a + p) c (φ w) := by
  intro t U hne
  rw [← ν.stateBasis.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, Finset.sum_apply, Finset.sum_apply] at hne
  obtain ⟨⟨s, S, e⟩, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [map_smul, Pi.smul_apply, Pi.smul_apply] at hk'
  obtain ⟨α, hα⟩ := ne_zero_iff.1 (right_ne_zero_of_smul hk')
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 hα
  obtain ⟨h₁, h₂, -⟩ :=
    hφ _ _ _ _ (ν.isStateHomogeneous_stateBasis n s S e) t U α β hβ
  have hsS : w s S ≠ 0 := fun h0 => by
    refine Finsupp.mem_support_iff.1 hk ?_
    simp [stateBasis, h0]
  obtain ⟨e₁, e₂⟩ := hw s S hsS
  refine ⟨by rw [h₁, e₁], ?_⟩
  rw [← natCast_height, h₂, add_zero, natCast_height, e₂]

end Marking

namespace MarkingMatching

variable {D D' : LinkDiagram} {μ : LinkMarking D} {μ' : LinkMarking D'} {b : ℕ}
  {T T' : VirtualTangleDiagram b} {ν : Marking T} {ν' : Marking T'}

/-- The matching `N` matches the images of what `M` matches in the two tangles, and their boundary
points with one another. -/
def MatchesImages (N : MarkingMatching μ μ') (ι : TangleEmbedding μ ν)
    (κ : TangleEmbedding μ' ν') (M : MarkingMatching ν ν') : Prop :=
  (∀ a a', a' ∈ M.crossings a → κ.crossing a' ∈ N.crossings (ι.crossing a)) ∧
    (∀ r r', r' ∈ M.arcs r → κ.arc r' ∈ N.arcs (ι.arc r)) ∧
      (∀ m m', m' ∈ M.marks m → κ.mark (.inl m') ∈ N.marks (ι.mark (.inl m))) ∧
        ∀ j, κ.mark (.inr j) ∈ N.marks (ι.mark (.inr j))

end MarkingMatching

/-- What is matched in the pieces is matched in the cut diagrams. -/
theorem FilledMarking.matchesImages_lift {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0}
    {T T' : ∀ i, VirtualTangleDiagram (k i)} {D D' : LinkDiagram}
    {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
    {c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D')}
    {hdir : A.IsDirected (fun i => (T i).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D).isInward}
    {hdir' : A.IsDirected (fun i => (T' i).isInward)
      (VirtualTangleDiagram.ofLinkDiagram D').isInward}
    {ν : ∀ i, Marking (T i)} {ν' : ∀ i, Marking (T' i)}
    (F : FilledMarking c hdir ν) (F' : FilledMarking c' hdir' ν')
    (hin : ∀ i, (T' i).isInward = (T i).isInward)
    (hl : (VirtualTangleDiagram.ofLinkDiagram D').isInward =
      (VirtualTangleDiagram.ofLinkDiagram D).isInward)
    (M : ∀ i, MarkingMatching (ν i) (ν' i)) (i : Fin d) :
    (F.lift F' hin hl M).MatchesImages (F.embedding i) (F'.embedding i) (M i) := by
  refine ⟨fun a a' h => ?_, fun r r' h => ?_, fun m m' h => ?_, fun j => ?_⟩
  · show congrPEquiv c.crossing c'.crossing _ (c.crossing ⟨i, a⟩) = some (c'.crossing ⟨i, a'⟩)
    rw [congrPEquiv_apply]
    show (((M i).crossings a).map _).map _ = _
    rw [Option.mem_def.1 h]
    rfl
  · show congrPEquiv F.arcEquiv F'.arcEquiv _ (F.arcEquiv (.inl ⟨i, r⟩)) =
      some (F'.arcEquiv (.inl ⟨i, r'⟩))
    rw [congrPEquiv_apply]
    show ((((M i).arcs r).map _).map _).map _ = _
    rw [Option.mem_def.1 h]
    rfl
  · show congrPEquiv F.mark F'.mark _ (F.mark (.inr (.inr ⟨i, m⟩))) =
      some (F'.mark (.inr (.inr ⟨i, m'⟩)))
    rw [congrPEquiv_apply, Option.mem_def.1 ((namesPEquiv_piece i m _).2 ⟨m', h, rfl⟩)]
    rfl
  · show congrPEquiv F.mark F'.mark _ (F.mark (.inl ⟨i, j⟩)) = some _
    rw [congrPEquiv_apply]
    rfl

namespace InnerTangle

variable {D₀ D₁ D₂ D₃ : LinkDiagram} {μ₀ : LinkMarking D₀} {μ₁ : LinkMarking D₁}
  {μ₂ : LinkMarking D₂} {μ₃ : LinkMarking D₃} {h₀ : ∀ x, 0 < μ₀.circleMarks x}
  {h₁ : ∀ x, 0 < μ₁.circleMarks x} {h₂ : ∀ x, 0 < μ₂.circleMarks x}
  {h₃ : ∀ x, 0 < μ₃.circleMarks x} {n : ℕ} {p p' : ZMod 2} {q q' : ℤ}

/-- A pure chain map of a pair of tangles with least markings gives one, acting on them alike, of a
pair matched to them with least markings: it is pure, null exactly when the first is, and an
equivalence if that is one. Its component without marks outside is that of the first. -/
theorem exists_isPure_carried {b : ℕ} {T T' U U' : VirtualTangleDiagram b} {ν : Marking T}
    {ν' : Marking T'} {τ : Marking U} {τ' : Marking U'} (hν : ν = Marking.minimal T)
    (hν' : ν' = Marking.minimal T') (hτ : τ = Marking.minimal U) (hτ' : τ' = Marking.minimal U')
    (e : U = T) (e' : U' = T') {L : MarkingMatching μ₀ μ₁} {M : MarkingMatching μ₂ μ₃}
    (I : InnerTangle (L.toReplacement h₀ h₁) ν ν') (J : InnerTangle (M.toReplacement h₂ h₃) τ τ')
    {N : MarkingMatching μ₀ μ₂} {N' : MarkingMatching μ₁ μ₃}
    (hN : N.MatchesImages I.source J.source
      (cast (by rw [hν, hτ]) (MarkingMatching.minimal e)))
    (hN' : N'.MatchesImages I.target J.target
      (cast (by rw [hν', hτ']) (MarkingMatching.minimal e')))
    {f : μ₀.Chain →ₗ[ℚ] μ₁.Chain} (hf : (L.toReplacement h₀ h₁).IsChainMap n p q f)
    (hp : I.source.IsPure I.target f) :
    ∃ (g : μ₂.Chain →ₗ[ℚ] μ₃.Chain) (J' : InnerTangle (M.toReplacement h₂ h₃) ν ν')
      (φ : ν.StateChain →ₗ[MvPolynomial (Fin b) ℚ] ν'.StateChain),
      (M.toReplacement h₂ h₃).IsChainMap n p q g ∧ J.source.IsPure J.target g ∧
      ((M.toReplacement h₂ h₃).IsNullHomotopic n p q g ↔
        (L.toReplacement h₀ h₁).IsNullHomotopic n p q f) ∧
      (q = 0 → (L.toReplacement h₀ h₁).IsHomotopyEquivalence n p f →
        (M.toReplacement h₂ h₃).IsHomotopyEquivalence n p g) ∧
      (N.toReplacement h₀ h₂).Carries I.source J'.source ∧
      (N'.toReplacement h₁ h₃).Carries I.target J'.target ∧
      (∀ a c w, ν.HasParities a c w → ν'.HasParities (a + p) c (φ w)) ∧
      (∀ w, f (I.source.extend w) = I.target.extend (φ w)) ∧
      (∀ w, g (J'.source.extend w) = J'.target.extend (φ w)) ∧
      ∀ hg : (M.toReplacement h₂ h₃).IsOutsideLinear p 0 g,
        HEq (J.component hg 0) (I.component hf.1 0) := by
  subst e e' hν hν' hτ hτ'
  obtain ⟨g, φ, hφ, hg, hgp, hfw, hgw, hnull, heq⟩ := I.exists_isPure_same J hf hp
  refine ⟨g, J, φ, hg, hgp, hnull, heq, ?_, ?_, fun a c w hw => hφ.1.hasParities hw, hfw, hgw,
    fun hg => heq_of_eq (LinearMap.ext fun w => ?_)⟩
  case refine_3 =>
    exact ((congrArg _ (hgw w)).trans (J.target.coefficient_zero_extend _)).trans
      ((congrArg _ (hfw w)).trans (I.target.coefficient_zero_extend _)).symm
  · exact ⟨fun x => hN.1 x x rfl, fun r => hN.2.1 r r rfl,
      fun m => m.casesOn (fun m => hN.2.2.1 m m rfl) hN.2.2.2⟩
  · exact ⟨fun x => hN'.1 x x rfl, fun r => hN'.2.1 r r rfl,
      fun m => m.casesOn (fun m => hN'.2.2.1 m m rfl) hN'.2.2.2⟩

variable {b d : ℕ} {T T' : VirtualTangleDiagram b} {U U' : VirtualTangleDiagram d}
  {ν : Marking T} {ν' : Marking T'} {τ : Marking U} {τ' : Marking U'}
  {L : MarkingMatching μ₀ μ₁} {L' : MarkingMatching μ₂ μ₃} {N : MarkingMatching μ₀ μ₂}
  {N' : MarkingMatching μ₁ μ₃}

/-- In a square of replacements whose insides are two tangles apart, maps acting on each tangle
alike interchange up to the sign of their parities. -/
theorem comp_eq_smul_comp (I : InnerTangle (L.toReplacement h₀ h₁) ν ν')
    (I' : InnerTangle (L'.toReplacement h₂ h₃) ν ν') (J : InnerTangle (N.toReplacement h₀ h₂) τ τ')
    (J' : InnerTangle (N'.toReplacement h₁ h₃) τ τ')
    (hI : (N.toReplacement h₀ h₂).Carries I.source I'.source)
    (hI' : (N'.toReplacement h₁ h₃).Carries I.target I'.target)
    (hJ : (L.toReplacement h₀ h₁).Carries J.source J'.source)
    (hJ' : (L'.toReplacement h₂ h₃).Carries J.target J'.target)
    (hσ : L.crossings.trans N'.crossings = N.crossings.trans L'.crossings)
    (hτ : L.marks.trans N'.marks = N.marks.trans L'.marks)
    (hα : L.arcs.trans N'.arcs = N.arcs.trans L'.arcs)
    {f : μ₀.Chain →ₗ[ℚ] μ₁.Chain} {f₂ : μ₂.Chain →ₗ[ℚ] μ₃.Chain}
    {g : μ₀.Chain →ₗ[ℚ] μ₂.Chain} {g₁ : μ₁.Chain →ₗ[ℚ] μ₃.Chain}
    (hf : (L.toReplacement h₀ h₁).IsOutsideLinear p 0 f)
    (hf₂ : (L'.toReplacement h₂ h₃).IsOutsideLinear p 0 f₂)
    (hg : (N.toReplacement h₀ h₂).IsOutsideLinear p' 0 g)
    (hg₁ : (N'.toReplacement h₁ h₃).IsOutsideLinear p' 0 g₁)
    {φ : ν.StateChain → ν'.StateChain} {ψ : τ.StateChain → τ'.StateChain}
    (hfφ : ∀ w, f (I.source.extend w) = I.target.extend (φ w))
    (hf₂φ : ∀ w, f₂ (I'.source.extend w) = I'.target.extend (φ w))
    (hgψ : ∀ w, g (J.source.extend w) = J.target.extend (ψ w))
    (hg₁ψ : ∀ w, g₁ (J'.source.extend w) = J'.target.extend (ψ w))
    (hφ : ∀ a c w, ν.HasParities a c w → ν'.HasParities (a + p) c (φ w))
    (hψ : ∀ a c w, τ.HasParities a c w → τ'.HasParities (a + p') c (ψ w)) :
    g₁ ∘ₗ f = (-1 : ℚ) ^ (p * p').val • f₂ ∘ₗ g := by
  -- what is in neither tangle passes through both composites
  have key : ∀ {A₀ A₁ A₂ A₃ : Type} {l : A₀ ≃. A₁} {n' : A₁ ≃. A₃} {n : A₀ ≃. A₂} {l' : A₂ ≃. A₃}
      {P Q : A₀ → Prop} {Q₁ : A₁ → Prop}, l.trans n' = n.trans l' → (∀ x, l x = none → P x) →
      (∀ y, n' y = none → Q₁ y) → (∀ x y, y ∈ l x → Q₁ y → Q x) → ∀ x, P x ∨ Q x ∨
        ∃ x₁ x₂ x₃, x₁ ∈ l x ∧ x₃ ∈ n' x₁ ∧ x₂ ∈ n x ∧ x₃ ∈ l' x₂ := by
    intro A₀ A₁ A₂ A₃ l n' n l' P Q Q₁ h hl hn hQ x
    by_cases hx : l x = none
    · exact .inl (hl x hx)
    obtain ⟨x₁, hx⟩ := Option.ne_none_iff_exists'.1 hx
    by_cases hx₁ : n' x₁ = none
    · exact .inr (.inl (hQ x x₁ hx (hn x₁ hx₁)))
    obtain ⟨x₃, hx₁⟩ := Option.ne_none_iff_exists'.1 hx₁
    obtain ⟨x₂, hx₂, hx₃⟩ :=
      (PEquiv.mem_trans n l' x x₃).1 (h ▸ (PEquiv.mem_trans l n' x x₃).2 ⟨x₁, hx, hx₁⟩)
    exact .inr (.inr ⟨x₁, x₂, x₃, hx, hx₁, hx₂, hx₃⟩)
  have hσ' := key hσ (fun x => (I.crossings_eq_none_iff x).1)
    (fun y => (J'.crossings_eq_none_iff y).1)
    (Q := (· ∈ Set.range J.source.crossing)) fun x y hy ha => by
      obtain ⟨a, rfl⟩ := ha
      exact ⟨a, (PEquiv.inj L.crossings hy (hJ.1 a)).symm⟩
  have hτ' := key hτ (fun x => (I.marks_eq_none_iff x).1) (fun y => (J'.marks_eq_none_iff y).1)
    (Q := (· ∈ Set.range J.source.mark)) fun x y hy ha => by
      obtain ⟨a, rfl⟩ := ha
      exact ⟨_, (PEquiv.inj L.marks hy (hJ.2.2 (.inl a))).symm⟩
  have hα' := key hα (fun x => (I.arcs_eq_none_iff x).1) (fun y => (J'.arcs_eq_none_iff y).1)
    (Q := (· ∈ Set.range J.source.arc)) fun x y hy ha => by
      obtain ⟨a, rfl⟩ := ha
      exact ⟨a, (PEquiv.inj L.arcs hy (hJ.2.1 a)).symm⟩
  have pass : ∀ {u : μ₀.Chain →ₗ[ℚ] μ₀.Chain} {u₁ : μ₁.Chain →ₗ[ℚ] μ₁.Chain}
      {u₂ : μ₂.Chain →ₗ[ℚ] μ₂.Chain} {u₃ : μ₃.Chain →ₗ[ℚ] μ₃.Chain} (s s' : ℚ),
      f ∘ₗ u = s • u₁ ∘ₗ f → g₁ ∘ₗ u₁ = s' • u₃ ∘ₗ g₁ → g ∘ₗ u = s' • u₂ ∘ₗ g →
      f₂ ∘ₗ u₂ = s • u₃ ∘ₗ f₂ → ∀ v, g₁ (f (u v)) = ((s * s') • u₃) (g₁ (f v)) ∧
        f₂ (g (u v)) = ((s * s') • u₃) (f₂ (g v)) := by
    intro u u₁ u₂ u₃ s s' a₁ a₃ a₂ a₄ v
    have b₁ : f (u v) = s • u₁ (f v) := LinearMap.congr_fun a₁ v
    have b₃ : g₁ (u₁ (f v)) = s' • u₃ (g₁ (f v)) := LinearMap.congr_fun a₃ (f v)
    have b₂ : g (u v) = s' • u₂ (g v) := LinearMap.congr_fun a₂ v
    have b₄ : f₂ (u₂ (g v)) = s • u₃ (f₂ (g v)) := LinearMap.congr_fun a₄ (g v)
    rw [b₁, b₂, map_smul, map_smul, b₃, b₄, smul_smul, smul_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, mul_comm s' s]
    exact ⟨rfl, rfl⟩
  have main := TangleEmbedding.comp_eq_smul_comp (γ := (0 : ZMod 2)) (δ := (0 : ZMod 2))
    (α := p) (β := p') hfφ hf₂φ hgψ hg₁ψ
    (fun a c w h => by simpa using hφ a c w h) (fun a c w h => by simpa using hψ a c w h)
    (hJ.intertwines hf) (hJ'.intertwines hf₂) (hI.intertwines hg) (hI'.intertwines hg₁)
    ?_ ?_ ?_
  · rw [main]
    congr 3
    exact (by decide : ∀ a c : ZMod 2, a * c + c * a + a * c + 0 * 0 + 0 * 0 + 0 * 0 = a * c) p p'
  · intro r
    induction r using Fin.addCases with
    | left u =>
      obtain ⟨⟨x, t⟩, rfl⟩ := finProdFinEquiv.surjective u
      rcases hσ' x with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨x₁, x₂, x₃, e₁, e₁', e₂, e₂'⟩
      · exact .inl ⟨_, I.source.row_crossing a t⟩
      · exact .inr (.inl ⟨_, J.source.row_crossing a t⟩)
      · exact .inr (.inr ⟨_, pass _ _ (hf.2.1 _ _ (.inl ⟨x, x₁, t, e₁, rfl, rfl⟩)).1
          (hg₁.2.1 _ _ (.inl ⟨x₁, x₃, t, e₁', rfl, rfl⟩)).1
          (hg.2.1 _ _ (.inl ⟨x, x₂, t, e₂, rfl, rfl⟩)).1
          (hf₂.2.1 _ _ (.inl ⟨x₂, x₃, t, e₂', rfl, rfl⟩)).1⟩)
    | right j =>
      rcases hα' j with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨x₁, x₂, x₃, e₁, e₁', e₂, e₂'⟩
      · exact .inl ⟨_, I.source.row_arc a⟩
      · exact .inr (.inl ⟨_, J.source.row_arc a⟩)
      · exact .inr (.inr ⟨_, pass _ _ (hf.2.1 _ _ (.inr ⟨j, x₁, e₁, rfl, rfl⟩)).1
          (hg₁.2.1 _ _ (.inr ⟨x₁, x₃, e₁', rfl, rfl⟩)).1
          (hg.2.1 _ _ (.inr ⟨j, x₂, e₂, rfl, rfl⟩)).1
          (hf₂.2.1 _ _ (.inr ⟨x₂, x₃, e₂', rfl, rfl⟩)).1⟩)
  · intro x
    rcases hσ' x with h | h | ⟨x₁, x₂, x₃, e₁, e₁', e₂, e₂'⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨_, pass _ _ (hf.2.2 _ _ e₁).1 (hg₁.2.2 _ _ e₁').1 (hg.2.2 _ _ e₂).1
        (hf₂.2.2 _ _ e₂').1⟩)
  · intro m
    rcases hτ' m with ⟨a, rfl⟩ | h | ⟨x₁, x₂, x₃, e₁, e₁', e₂, e₂'⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨DistribSMul.toLinearMap ℚ μ₃.Chain (MvPolynomial.X x₃ : μ₃.Ring), fun v =>
        ⟨(congrArg g₁ (hf.1 _ _ e₁ v)).trans (hg₁.1 _ _ e₁' (f v)),
          (congrArg f₂ (hg.1 _ _ e₂ v)).trans (hf₂.1 _ _ e₂' (g v))⟩⟩)

end InnerTangle

namespace DiscCut

variable {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D₀ D₁ D₂ D₃ : LinkDiagram}
  {C₀ : DiscCut A D₀} {C₁ : DiscCut A D₁} {C₂ : DiscCut A D₂} {C₃ : DiscCut A D₃}
  {i : Fin (1 + N)}

lemma SharesPieces.tangle_eq (h : C₀.SharesPieces C₁) {l : Fin (1 + N)}
    (hl : l ≠ Fin.castAdd N 0) : C₁.tangle l = C₀.tangle l := by
  induction l using Fin.addCases with
  | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hl
  | right x => exact h.1 x

lemma pieceMatchings_of_ne (h : C₀.SharesPieces C₁) {l : Fin (1 + N)}
    (hl : l ≠ Fin.castAdd N 0) :
    pieceMatchings h l =
      cast (by simp only [pieceMarkings_eq]) (MarkingMatching.minimal (h.tangle_eq hl)) := by
  induction l using Fin.addCases with
  | left z => exact absurd (congrArg _ (Subsingleton.elim z 0)) hl
  | right x => exact atDisc_outside _ _ x

lemma holeMatchings_of_ne (h : C₀.SharesPiecesOff C₁ i) {l : Fin (1 + N)} (hl : l ≠ i) :
    holeMatchings h l =
      cast (by simp only [pieceMarkings_eq]) (MarkingMatching.minimal (h.1 l hl)) :=
  dif_neg hl

/-- The pieces off the disc and off the hole are matched alike both ways round the square. -/
lemma isTrans_square (hi : i ≠ Fin.castAdd N 0) (h01 : C₀.SharesPieces C₁)
    (o02 : C₀.SharesPiecesOff C₂ i) (h23 : C₂.SharesPieces C₃)
    (o13 : C₁.SharesPiecesOff C₃ i) (l : Fin (1 + N)) :
    ∃ R, (pieceMatchings h01 l).IsTrans (holeMatchings o13 l) R ∧
      (holeMatchings o02 l).IsTrans (pieceMatchings h23 l) R := by
  by_cases hl : l = Fin.castAdd N 0
  · subst hl
    exact ⟨⊥, ⟨PEquiv.bot_trans _, PEquiv.bot_trans _, PEquiv.bot_trans _⟩,
      ⟨PEquiv.trans_bot _, PEquiv.trans_bot _, PEquiv.trans_bot _⟩⟩
  by_cases hl' : l = i
  · subst hl'
    rw [holeMatchings_self, holeMatchings_self]
    exact ⟨⊥, ⟨PEquiv.trans_bot _, PEquiv.trans_bot _, PEquiv.trans_bot _⟩,
      ⟨PEquiv.bot_trans _, PEquiv.bot_trans _, PEquiv.bot_trans _⟩⟩
  rw [pieceMatchings_of_ne h01 hl, pieceMatchings_of_ne h23 hl, holeMatchings_of_ne o13 hl',
    holeMatchings_of_ne o02 hl']
  refine ⟨cast (by simp only [pieceMarkings_eq]) (MarkingMatching.minimal
      ((o13.1 l hl').trans (h01.tangle_eq hl))), ?_, ?_⟩
  · exact (MarkingMatching.isTrans_minimal _ _).cast (pieceMarkings_eq C₀ l)
      (pieceMarkings_eq C₁ l) (pieceMarkings_eq C₃ l) _ _ _
  · exact (MarkingMatching.isTrans_minimal _ _).cast (pieceMarkings_eq C₀ l)
      (pieceMarkings_eq C₂ l) (pieceMarkings_eq C₃ l) _ _ _

variable {n : ℕ} {p p' : ZMod 2} {q q' : ℤ}

/-- In a square of cut diagrams that differ over the disc and at one hole, a pure chain map over
the disc and one at the hole give such maps on the two other sides, null exactly when they are, and
the two composites differ by a nonzero rational factor. -/
theorem exists_interchange (hi : i ≠ Fin.castAdd N 0) (h01 : C₀.SharesPieces C₁)
    (o02 : C₀.SharesPiecesOff C₂ i) (h23 : C₂.SharesPieces C₃)
    (o13 : C₁.SharesPiecesOff C₃ i)
    {f : (replacement h01).marking.Chain →ₗ[ℚ] (replacement h01).marking'.Chain}
    (hf : (replacement h01).IsChainMap n p q f)
    (hfp : (innerTangle h01).source.IsPure (innerTangle h01).target f)
    {g : (holeReplacement o02).marking.Chain →ₗ[ℚ] (holeReplacement o02).marking'.Chain}
    (hg : (holeReplacement o02).IsChainMap n p' q' g)
    (hgp : (holeTangle o02).source.IsPure (holeTangle o02).target g) :
    ∃ (f₂ : (replacement h23).marking.Chain →ₗ[ℚ] (replacement h23).marking'.Chain)
      (g₁ : (holeReplacement o13).marking.Chain →ₗ[ℚ] (holeReplacement o13).marking'.Chain),
      ((replacement h23).IsChainMap n p q f₂ ∧
        (innerTangle h23).source.IsPure (innerTangle h23).target f₂ ∧
        ((replacement h23).IsNullHomotopic n p q f₂ ↔
          (replacement h01).IsNullHomotopic n p q f) ∧
        (q = 0 → (replacement h01).IsHomotopyEquivalence n p f →
          (replacement h23).IsHomotopyEquivalence n p f₂) ∧
        ∀ hf₂ : (replacement h23).IsOutsideLinear p 0 f₂,
          HEq ((innerTangle h23).component hf₂ 0) ((innerTangle h01).component hf.1 0)) ∧
      ((holeReplacement o13).IsChainMap n p' q' g₁ ∧
        (holeTangle o13).source.IsPure (holeTangle o13).target g₁ ∧
        ((holeReplacement o13).IsNullHomotopic n p' q' g₁ ↔
          (holeReplacement o02).IsNullHomotopic n p' q' g)) ∧
      ∃ ε : ℚ, ε ≠ 0 ∧ g₁ ∘ₗ f = ε • f₂ ∘ₗ g := by
  have m02 := C₀.filling.matchesImages_lift C₂.filling o02.isInward_tangle_eq
    (funext fun o => o.elim0) (holeMatchings o02) (Fin.castAdd N 0)
  have m13 := C₁.filling.matchesImages_lift C₃.filling o13.isInward_tangle_eq
    (funext fun o => o.elim0) (holeMatchings o13) (Fin.castAdd N 0)
  rw [holeMatchings_of_ne o02 hi.symm] at m02
  rw [holeMatchings_of_ne o13 hi.symm] at m13
  obtain ⟨f₂, I', φ, hf₂, hf₂p, hf₂n, hf₂e, cI, cI', hφ, hfφ, hf₂φ, hc⟩ :=
    InnerTangle.exists_isPure_carried rfl rfl rfl rfl (o02.1 _ hi.symm) (o13.1 _ hi.symm)
      (innerTangle h01) (innerTangle h23) m02 m13 hf hfp
  have m01 := C₀.filling.matchesImages_lift C₁.filling h01.isInward_tangle_eq
    (funext fun o => o.elim0) (pieceMatchings h01) i
  have m23 := C₂.filling.matchesImages_lift C₃.filling h23.isInward_tangle_eq
    (funext fun o => o.elim0) (pieceMatchings h23) i
  rw [pieceMatchings_of_ne h01 hi] at m01
  rw [pieceMatchings_of_ne h23 hi] at m23
  obtain ⟨g₁, J', ψ, hg₁, hg₁p, hg₁n, -, cJ, cJ', hψ, hgψ, hg₁ψ, -⟩ :=
    InnerTangle.exists_isPure_carried (pieceMarkings_eq C₀ i) (pieceMarkings_eq C₂ i)
      (pieceMarkings_eq C₁ i) (pieceMarkings_eq C₃ i) (h01.tangle_eq hi) (h23.tangle_eq hi)
      (holeTangle o02) (holeTangle o13) m01 m23 hg hgp
  refine ⟨f₂, g₁, ⟨hf₂, hf₂p, hf₂n, hf₂e, hc⟩, ⟨hg₁, hg₁p, hg₁n⟩, _,
    pow_ne_zero (p * p').val (neg_ne_zero.2 one_ne_zero), ?_⟩
  choose R hR hR' using isTrans_square hi h01 o02 h23 o13
  obtain ⟨tσ, tτ, tα⟩ := C₀.filling.isTrans_lift C₁.filling C₃.filling h01.isInward_tangle_eq
    (funext fun o => o.elim0) o13.isInward_tangle_eq (funext fun o => o.elim0) hR
  obtain ⟨tσ', tτ', tα'⟩ := C₀.filling.isTrans_lift C₂.filling C₃.filling o02.isInward_tangle_eq
    (funext fun o => o.elim0) h23.isInward_tangle_eq (funext fun o => o.elim0) hR'
  exact InnerTangle.comp_eq_smul_comp (innerTangle h01) I' (holeTangle o02) J' cI cI' cJ cJ'
    (tσ.trans tσ'.symm) (tτ.trans tτ'.symm) (tα.trans tα'.symm) hf.1 hf₂.1 hg.1 hg₁.1
    hfφ hf₂φ hgψ hg₁ψ hφ hψ

end DiscCut

end Canon.LinkHomology.KhovanovRozansky

end
