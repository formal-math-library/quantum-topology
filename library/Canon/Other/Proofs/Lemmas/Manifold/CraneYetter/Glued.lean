import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SplitSum
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PointStraightening
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem

/-!
# Three-spheres glued along a connected graph

Finitely many three-spheres glued along pairs of discs which connect them are joined first along
a spanning tree, which gives one sphere, and then that sphere to itself. So the glued manifold is
presented by as many split unknots framed zero as there are pairs more than pieces, and one.

## Main results

* `SphereGluingData.isConnected_of_reflTransGen`: pieces joined by chains of pairs;
* `SphereGluingData.exists_presents_isGlued_spheres`: spheres glued along a connected graph;
* `SphereGluingData.exists_isKirbyEquivalent_flatUnknots`: a link presenting such a manifold is
  Kirby equivalent to the split unknots.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.SphereGluingData

open Smoothing

variable {ι σ : Type}

/-- The pairs connect the pieces: a set of pieces which contains with one end of each pair also
the other is empty or everything. -/
def IsConnected (D : SphereGluingData ι σ) : Prop :=
  ∀ S : Set ι, S.Nonempty → (∀ s, D.piece s true ∈ S ↔ D.piece s false ∈ S) → S = univ

/-- If any two pieces are joined by a chain of pairs, the pairs connect the pieces. -/
theorem isConnected_of_reflTransGen (D : SphereGluingData ι σ)
    (h : ∀ a b, Relation.ReflTransGen (fun a b => ∃ s c, D.piece s c = a ∧ D.piece s (!c) = b)
      a b) : D.IsConnected := fun S ⟨a, ha⟩ hS => eq_univ_of_forall fun b => by
  induction h a b with
  | refl => exact ha
  | tail _ hbc ih =>
    obtain ⟨s, c, rfl, rfl⟩ := hbc
    cases c
    · exact (hS s).2 ih
    · exact (hS s).1 ih

/-- Data with only one piece are data of gluing that piece to itself. -/
theorem exists_unit [Finite σ] (D : SphereGluingData ι σ) {a₀ : ι} (h : ∀ a, a = a₀) :
    ∃ D' : SphereGluingData Unit σ, D'.part () = D.part a₀ ∧
      ∀ N : ClosedOrientedManifold 3, D'.IsGlued N → D.IsGlued N := by
  have hex : ∀ a, ∃ u : (D.part a).carrier ≃ₜ (D.part a₀).carrier,
      IsTopologicallyOrientationPreserving (D.part a).orientation (D.part a₀).orientation u ∧
      IsTopologicallyOrientationPreserving (-(D.part a).orientation) (-(D.part a₀).orientation)
        u ∧ ∀ x, (⟨a₀, u x⟩ : D.Parts) = ⟨a, x⟩ := fun a => by
    obtain rfl := h a
    exact ⟨Homeomorph.refl _, isTopologicallyOrientationPreserving_of_mdifferentiable
      mdifferentiable_id (isOrientationPreserving_id _),
      isTopologicallyOrientationPreserving_of_mdifferentiable
      mdifferentiable_id (isOrientationPreserving_id _), fun _ => rfl⟩
  choose u hu hun hus using hex
  let D' : SphereGluingData Unit σ :=
    { part := fun _ => D.part a₀
      piece := fun _ _ => ()
      disc := fun s b => u _ ∘ D.disc s b
      isOpenEmbedding := fun s b => (u _).isOpenEmbedding.comp (D.isOpenEmbedding s b)
      orientation_true := fun s => (hu _).homeomorph_comp (D.orientation_true s)
      orientation_false := fun s => (hun _).homeomorph_comp (D.orientation_false s)
      disjoint := fun x y hxy => disjoint_left.2 fun z hx hy => hxy <| by
        obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hx
        obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := hy
        have e' := congrArg (fun z => (⟨a₀, z.2⟩ : D.Parts)) e
        simp only [comp_apply, hus] at e'
        obtain ⟨h₁, h₂, -⟩ := eq_of_discIn_eq (D := D) (mem_closedBall_zero_iff.1 hw)
          (mem_closedBall_zero_iff.1 hv) e'
        exact (Prod.ext h₁ h₂).symm }
  refine ⟨D', rfl, fun N hN => ?_⟩
  obtain ⟨q, f, -, -, hf⟩ := hN.extend (D₀ := D') (D := D) (φ := fun _ : Unit => a₀)
    (injective_of_subsingleton _) (fun _ => Homeomorph.refl _)
    (fun _ => isTopologicallyOrientationPreserving_of_mdifferentiable mdifferentiable_id
      (isOrientationPreserving_id _))
    (fun s b v _ => hus _ (D.disc s b v))
  exact hf.isGlued none fun
    | none => rfl
    | some ⟨a, ha⟩ => absurd ⟨(), (h a).symm⟩ ha

/-- Three-spheres connected by pairs of discs are glued to a manifold presented by split unknots
framed zero, one more than the pairs exceed the pieces. -/
theorem exists_presents_isGlued_spheres [Finite ι] [Finite σ] [Nonempty ι]
    (D : SphereGluingData ι σ)
    (hS : ∀ a, AreOrientedHomeomorphic (D.part a).orientation (ManifoldOrientation.sphere 3))
    (hD : D.IsConnected) :
    ∃ (Q : ℕ → SpatialFramedLink) (n : ℕ), n + Nat.card ι = Nat.card σ + 1 ∧
      (Q 0).numComponents = 0 ∧
      (∀ i < n, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
      ∃ N : ClosedOrientedManifold 3, D.IsGlued N ∧
        (Q n).IsSurgeryPresentation N.orientation := by
  obtain ⟨p, hp⟩ : ∃ p, Nat.card ι = p + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Nat.card_pos).symm⟩
  let L₀ : SpatialFramedLink :=
    { toLink := Link.unlink 0, framing := fun i => i.elim0, isFraming := fun i => i.elim0 }
  have hL₀ : L₀.IsSurgeryPresentation orientedSphereThree.orientation :=
    SpatialFramedLink.isSurgeryPresentation_of_numComponents_eq_zero (L := L₀) rfl
  induction p generalizing ι σ with
  | zero =>
    obtain ⟨hsub, ⟨a₀⟩⟩ := Nat.card_eq_one_iff_unique.1 hp
    obtain ⟨D', hD', hglue⟩ := D.exists_unit (a₀ := a₀) fun a => Subsingleton.elim a a₀
    obtain ⟨Q, hQ0, hQ, N, hN, hQn⟩ := exists_isGlued_self handleStraightens_zero (Nat.card σ) D'
      hL₀ (by rw [hD']; exact (hS a₀).symm) rfl
    exact ⟨Q, Nat.card σ, by omega, by rw [hQ0]; rfl, hQ, N, hglue N hN, hQn⟩
  | succ p ih =>
    classical
    obtain ⟨s₀, hs₀⟩ : ∃ s, D.piece s true ≠ D.piece s false := by
      by_contra! he
      obtain ⟨a⟩ := ‹Nonempty ι›
      have h1 := hD {a} (singleton_nonempty a) fun s => by rw [he s]
      have : Nat.card ι = 1 := Nat.card_eq_one_iff_unique.2
        ⟨⟨fun x y => (show x ∈ ({a} : Set ι) from h1 ▸ mem_univ x).trans
          (show y ∈ ({a} : Set ι) from h1 ▸ mem_univ y).symm⟩, ⟨a⟩⟩
      omega
    obtain ⟨N₁, hN₁, q, f, hq, hq', hf⟩ := exists_isGluedBy_of_isSplitUnion handleStraightens_zero
      (D := D.comap (fun _ : Unit => s₀) (injective_of_subsingleton _)) (P := orientedSphereThree)
      (Q := orientedSphereThree) hs₀
      (SpatialFramedLink.isSplitUnion_of_numComponents_eq_zero (E := L₀) rfl L₀) hL₀ hL₀
      (hS _).symm (hS _).symm
    have hl : Injective (Subtype.val : {s // s ≠ s₀} → σ) := Subtype.val_injective
    have hdisj : ∀ (_ : Unit) (t : {s // s ≠ s₀}), s₀ ≠ t := fun _ t => t.2.symm
    have hcard : Nat.card {s // s ≠ s₀} + 1 = Nat.card σ := by
      rw [← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe s₀)]
    have hκ : Nat.card (Option {a // a ∉ range
        ((D.comap (fun _ : Unit => s₀) (injective_of_subsingleton _)).piece ())}) = p + 1 := by
      change Nat.card (Option {a // a ∉ range (D.piece s₀)}) = p + 1
      have h2 : Nat.card (range (D.piece s₀)) = 2 := by
        rw [Nat.card_range_of_injective (by
          rintro (_ | _) (_ | _) e <;> first | rfl | exact absurd e hs₀ | exact absurd e.symm hs₀),
          Nat.card_eq_fintype_card, Fintype.card_bool]
      have h3 := Nat.card_congr (Equiv.sumCompl fun a => a ∈ range (D.piece s₀))
      rw [Nat.card_sum] at h3
      rw [Finite.card_option]
      change Nat.card {a // a ∈ range (D.piece s₀)} = 2 at h2
      omega
    obtain ⟨Q, n, hn, hQ0, hQ, N, hN, hQn⟩ := ih (hf.induced hl hdisj)
      (fun c => by
        cases c with
        | none => exact hN₁.areOrientedHomeomorphic hL₀
        | some a => exact hS a.1)
      (fun S hne hsat => by
        have hpre : q ⁻¹' S = univ := hD _
          (by
            obtain ⟨c, hc⟩ := hne
            cases c with
            | none => exact ⟨_, show q (D.piece s₀ true) ∈ S from (hq true).symm ▸ hc⟩
            | some a => exact ⟨a.1, show q a.1 ∈ S from (hq' a.1 a.2).symm ▸ hc⟩)
          fun s => by
            by_cases hs : s = s₀
            · subst hs
              rw [mem_preimage, mem_preimage]
              exact iff_of_eq (congrArg (· ∈ S) ((hq true).trans (hq false).symm))
            · exact hsat ⟨s, hs⟩
        refine eq_univ_of_forall fun c => ?_
        cases c with
        | none => exact hq true ▸ (hpre.symm ▸ mem_univ _ : D.piece s₀ true ∈ q ⁻¹' S)
        | some a => exact hq' a.1 a.2 ▸ (hpre.symm ▸ mem_univ _ : a.1 ∈ q ⁻¹' S))
      hκ
    exact ⟨Q, n, by omega, hQ0, hQ, N, hf.isGlued_of_induced hl hdisj
      (fun s => (eq_or_ne s s₀).imp (fun h => ⟨(), h.symm⟩) fun h => ⟨⟨s, h⟩, rfl⟩) hN, hQn⟩

/-- A link presenting a manifold glued from three-spheres connected by pairs of discs is Kirby
equivalent to split unknots framed zero, one more than the pairs exceed the pieces. -/
theorem exists_isKirbyEquivalent_flatUnknots [Finite ι] [Finite σ] [Nonempty ι]
    (D : SphereGluingData ι σ)
    (hS : ∀ a, AreOrientedHomeomorphic (D.part a).orientation (ManifoldOrientation.sphere 3))
    (hD : D.IsConnected) {L : SpatialFramedLink} {N : ClosedOrientedManifold 3}
    (hL : L.IsSurgeryPresentation N.orientation) (hN : D.IsGlued N) :
    ∃ (Q : ℕ → SpatialFramedLink) (n : ℕ), n + Nat.card ι = Nat.card σ + 1 ∧
      (Q 0).numComponents = 0 ∧
      (∀ i < n, (Q i).IsSplitUnion CircleFraming.flatUnknot (Q (i + 1))) ∧
      L.IsKirbyEquivalent (Q n) := by
  obtain ⟨Q, n, hn, hQ0, hQ, N', hN', hQn⟩ := D.exists_presents_isGlued_spheres hS hD
  exact ⟨Q, n, hn, hQ0, hQ,
    (SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent hL hQn).1
      (hN.areOrientedHomeomorphic hN')⟩

end Canon.SphereGluingData

end
