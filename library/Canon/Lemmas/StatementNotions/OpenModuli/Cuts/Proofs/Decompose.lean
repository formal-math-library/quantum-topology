/-
Thick surfaces with filling systems are glued from thick strips and discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.MinimalCut
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Components
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.FewEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Flagged
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Gluing
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.JoinedIso

/-!
# Decomposition into strips and discs

Every filling system of a thick surface comes from a decomposition of the surface into thick strips
and thick discs.

## Main results

* `StatementNotions.OpenModuli.exists_joined_isThick_of_components`: thick unions of discs.
* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_isComposite`: the decomposition.
-/

open ChainFactorization Set Function Topology Manifold OpenClosedTFT
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

variable {L : Type u}

namespace SurfaceFamily

variable {α β : OpenClosedBoundary L} {m n : ℕ}

/-- Pullbacks have the same open boundaries at each component. -/
theorem endsAt_comap (X : SurfaceFamily α β n) (θ : Fin (m + 1) → Fin (n + 1)) (x : X.carrier) :
    (X.comap θ).endsAt x = X.endsAt x := by
  ext e
  let b : ExtendedSimplex m := (ExtendedSimplex.chart m).symm 0
  exact (mem_endsAt_iff (X := X.comap θ) b (middlePoint 0)).trans
    (mem_endsAt_iff (X := X) (ExtendedSimplex.map θ b) (middlePoint 0)).symm

/-- Smooth isomorphisms carry simply connected components to such components. -/
theorem IsSmoothIso.simplyConnectedSpace {X Y : SurfaceFamily α β n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (h : IsSmoothIso X Y φ) (b : ExtendedSimplex n)
    {x : X.carrier} (hx : SimplyConnectedSpace (connectedComponent x)) :
    SimplyConnectedSpace (connectedComponent (φ b x)) := by
  have hφ := h.isEmbeddingFamily.isOpenEmbedding b
  have h1 := image_connectedComponent hφ x
  rw [(h.surjective b).range_eq, connectedComponentIn_univ] at h1
  exact h1 ▸ hφ.isEmbedding.isSimplyConnected_image.2 hx

end SurfaceFamily

/-- **Thick discs**: a union of discs with its least filling system belongs to the component of a
thick one with the same order of open boundaries. -/
theorem exists_joined_isThick_of_components {α β : OpenBoundary L} {P : Type} [Preorder P]
    {R : Set (Fin α.1.numOpen ⊕ Fin β.1.numOpen) → Prop}
    {x : FlaggedFamily (orientationTheory L) α.1 β.1 0 P}
    (hx : ∀ p : x.surface.carrier, SimplyConnectedSpace (connectedComponent p) ∧
      R (x.surface.endsAt p)) (hf : ∀ k, x.flag k = x.surface.leastArcs) :
    ∃ y : FlaggedFamily (orientationTheory L) α.1 β.1 0 P,
      (flagSystem (orientationTheory L)).joined α β (.of P) x y ∧ y.surface.IsThick ∧
        (∀ p : y.surface.carrier, SimplyConnectedSpace (connectedComponent p) ∧
          R (y.surface.endsAt p)) ∧ y.surface.next = x.surface.next ∧
            ∀ k, y.flag k = y.surface.leastArcs := by
  obtain ⟨y, hy, h⟩ := exists_joined_isThick (isSmooth_orientationTheory L) x
  refine ⟨y, h, hy, (FlaggedFamily.iff_of_joined (Q := fun y =>
    (∀ p : y.surface.carrier, SimplyConnectedSpace (connectedComponent p) ∧
      R (y.surface.endsAt p)) ∧ y.surface.next = x.surface.next ∧
        ∀ k, y.flag k = y.surface.leastArcs) (fun {n x' y' φ} h hx => ?_) (fun x' θ => ?_) h).1
          ⟨hx, rfl, hf⟩⟩
  · have h' := h.choose.isSmoothIso
    let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
    refine ⟨fun p => ?_, h'.next_eq.trans hx.2.1,
      fun k => FlaggedFamily.flag_eq_leastArcs_of_isIso h (hx.2.2 k)⟩
    obtain ⟨q, rfl⟩ := h'.surjective b p
    exact ⟨h'.simplyConnectedSpace b (hx.1 q).1, (h'.endsAt_apply b q).symm ▸ (hx.1 q).2⟩
  · refine and_congr (forall_congr' fun p => and_congr .rfl ?_) (and_congr
        (by rw [show (x'.pull θ .id).surface.next = _ from next_comap x'.surface θ])
        (forall_congr' fun k => by
          rw [show (x'.pull θ .id).surface.leastArcs = _ from leastArcs_comap (X := x'.surface) θ]
          rfl))
    exact iff_of_eq (congrArg R (endsAt_comap x'.surface θ p))

namespace SurfaceFamily

variable {α β γ : OpenClosedBoundary L} {X Z : SurfaceFamily α β 0} {B : SurfaceFamily α γ 0}
  {D : SurfaceFamily γ β 0} {i : ExtendedSimplex 0 → B.carrier → Z.carrier}
  {j : ExtendedSimplex 0 → D.carrier → Z.carrier} {φ : ExtendedSimplex 0 → Z.carrier → X.carrier}

/-- The arcs of strips and discs. -/
theorem AreStripsDiscs.arcs_union_eq (hBD : AreStripsDiscs B D) (h : IsComposite B D Z i j)
    (b : ExtendedSimplex 0) : h.left.isEmbeddingFamily.arcs '' B.leastArcs ∪
      h.right.isEmbeddingFamily.arcs '' D.leastArcs =
        constantArcs _ ∪ h.right.isEmbeddingFamily.arcs '' arcClasses (D.collarStrip b) := by
  rw [leastArcs_eq_univ_of_next_next hBD.left hBD.next_next, image_univ]
  exact h.range_arcs_union_eq hBD.left hBD.next_next hBD.isRight_next b

/-- **Thick pieces**: if a thick surface is cut into strips and discs after a smooth isomorphism,
then it is cut into thick strips and discs after another one. -/
theorem IsThick.exists_isThick_pieces (hX : X.IsThick) (hBD : AreStripsDiscs B D)
    (h : IsComposite B D Z i j) (hφ : IsSmoothIso Z X φ) (b : ExtendedSimplex 0) :
    ∃ (B' : SurfaceFamily α γ 0) (D' : SurfaceFamily γ β 0) (Z' : SurfaceFamily α β 0)
      (i' : ExtendedSimplex 0 → B'.carrier → Z'.carrier)
      (j' : ExtendedSimplex 0 → D'.carrier → Z'.carrier)
      (φ' : ExtendedSimplex 0 → Z'.carrier → X.carrier) (h' : IsComposite B' D' Z' i' j')
      (hφ' : IsSmoothIso Z' X φ'), AreStripsDiscs B' D' ∧ B'.IsThick ∧ D'.IsThick ∧
        hφ.isEmbeddingFamily.arcs '' (constantArcs _ ∪
          h.right.isEmbeddingFamily.arcs '' arcClasses (D.collarStrip b)) =
        hφ'.isEmbeddingFamily.arcs '' (constantArcs _ ∪
          h'.right.isEmbeddingFamily.arcs '' arcClasses (D'.collarStrip b)) := by
  have hT := isSmooth_orientationTheory L
  let α' : OpenBoundary L := ⟨α, B.numClosed_in⟩
  let γ' : OpenBoundary L := ⟨γ, B.numClosed_out⟩
  let β' : OpenBoundary L := ⟨β, D.numClosed_out⟩
  obtain ⟨o⟩ := hT.nonempty B
  obtain ⟨o'⟩ := hT.nonempty D
  obtain ⟨p, hp⟩ := (orientationTheory L).exists_glues h o o'
  obtain ⟨q, hq⟩ := hT.exists_carries hφ p
  let x : FlaggedFamily (orientationTheory L) α'.1 γ'.1 0 PUnit := ⟨B, o, fun _ => B.leastArcs,
    fun _ => isFilling_leastArcs_of_components fun p => (hBD.left p).1, monotone_const⟩
  let y : FlaggedFamily (orientationTheory L) γ'.1 β'.1 0 PUnit := ⟨D, o', fun _ => D.leastArcs,
    fun _ => isFilling_leastArcs_of_components hBD.right, monotone_const⟩
  let z : FlaggedFamily (orientationTheory L) α'.1 β'.1 0 PUnit := ⟨Z, p, fun _ => _,
    fun k => h.isFilling (x.isFilling_flag k) (y.isFilling_flag k), fun _ _ _ => le_rfl⟩
  let u : FlaggedFamily (orientationTheory L) α'.1 β'.1 0 PUnit := ⟨X, q, fun _ => _,
    fun k => hφ.isFilling (z.isFilling_flag k), fun _ _ _ => le_rfl⟩
  have hzu : (flagSystem (orientationTheory L)).joined α' β' (.of PUnit) z u :=
    joined_of_isSmoothIso hT hφ hq fun _ => rfl
  obtain ⟨x', hx, hx', hxc, hxn, hxf⟩ := exists_joined_isThick_of_components (x := x)
    (R := Set.Nonempty) hBD.left fun _ => rfl
  obtain ⟨y', hy, hy', hyc, hyn, hyf⟩ := exists_joined_isThick_of_components (x := y)
    (R := fun _ => True) (fun p => ⟨hBD.right p, trivial⟩) fun _ => rfl
  obtain ⟨z', i', j', h'⟩ := x'.exists_isComposite y'
  have hzz : (flagSystem (orientationTheory L)).joined α' β' (.of PUnit) z z' :=
    (flagSystem (orientationTheory L)).components.isComposite_iso
      ⟨i, j, h, hp, fun _ => rfl⟩ ⟨i', j', h'⟩ hx hy
  obtain ⟨h', -, hf⟩ := h'
  obtain ⟨φ', hφ', -, hφf⟩ := exists_isSmoothIso_of_joined
    (((flagSystem (orientationTheory L)).joined α' β' (.of PUnit)).trans
      (((flagSystem (orientationTheory L)).joined α' β' (.of PUnit)).symm hzz) hzu)
    (h'.isThick hx' hy') hX
  have hBD' : AreStripsDiscs x'.surface y'.surface := by
    refine ⟨hxc, fun p => (hyc p).1, ?_, ?_, ?_, ?_⟩
    · rw [hxn]
      exact hBD.next_next
    · rw [hxn]
      exact hBD.next_ne
    · rw [hxn]
      exact hBD.isRight_next
    · rw [hxn, hyn]
      exact hBD.stable
  refine ⟨x'.surface, y'.surface, z'.surface, i', j', φ', h', hφ', hBD', hx', hy', ?_⟩
  have h1 := hφf ⟨⟩
  rw [hf, hxf, hyf, hBD'.arcs_union_eq h' b] at h1
  rw [← hBD.arcs_union_eq h b]
  exact h1

/-- **Decomposition into strips and discs**: every filling system of a thick surface comes from a
decomposition of the surface into thick strips and thick discs. -/
theorem IsThick.exists_isComposite (hX : X.IsThick)
    {A : Set (ArcClass ((𝓡∂ 2).boundary X.carrier))} (hA : X.IsFilling A) (b : ExtendedSimplex 0) :
    ∃ (γ : OpenClosedBoundary L) (B : SurfaceFamily α γ 0) (D : SurfaceFamily γ β 0)
      (Z : SurfaceFamily α β 0) (i : ExtendedSimplex 0 → B.carrier → Z.carrier)
      (j : ExtendedSimplex 0 → D.carrier → Z.carrier)
      (φ : ExtendedSimplex 0 → Z.carrier → X.carrier) (h : IsComposite B D Z i j)
      (hφ : IsSmoothIso Z X φ), γ.numClosed = 0 ∧ AreStripsDiscs B D ∧ B.IsThick ∧ D.IsThick ∧
        A = hφ.isEmbeddingFamily.arcs '' (constantArcs _ ∪
          h.right.isEmbeddingFamily.arcs '' arcClasses (D.collarStrip b)) := by
  obtain ⟨J, ι, w, c, hγ, hc, hA⟩ := hX.exists_areStripsDiscs hA b
  have hφ := (isSmoothIso_family J default).trans (isIso_family_default X).isSmoothIso
  obtain ⟨B, D, Z, i, j, φ, h, hφ', hBD, hB, hD, he⟩ :=
    hX.exists_isThick_pieces hc c.isComposite hφ b
  refine ⟨_, B, D, Z, i, j, φ, h, hφ', hγ, hBD, hB, hD, ?_⟩
  rw [← he, ← hA]
  exact (hφ.isEmbeddingFamily.image_arcs_eq_self (fun _ _ => rfl) A).symm

end SurfaceFamily

end StatementNotions.OpenModuli
