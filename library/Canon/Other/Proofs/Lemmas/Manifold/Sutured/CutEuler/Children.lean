import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscLoop
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.WidthChange
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Small
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover

/-!
# The children of a cut

For every admissible width the plus parts of the children have in total the Euler characteristic
of `R₊` and the sheet together, and the minus parts that of `R₋` and the sheet together. Spheres
in a child bound balls in it.

## Main results

* `Canon.Sutured.Piece.IsAdmissibleWidth.eulerCharacteristic_cut`
* `Canon.Sutured.Piece.sum_eulerCharacteristic_children`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The Euler characteristics of disjoint closed sets that fill a set add up to that of the set. -/
theorem sum_eulerCharacteristic_of_isClosed {X : Type} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    {A : Set X} {C : ι → Set X} (hc : ∀ i, IsClosed (C i)) (hd : Pairwise (Disjoint on C))
    (hA : ⋃ i, C i = A) {a : ℤ} (ha : HasEulerChar A a) :
    ∑ i, eulerCharacteristic (C i) = a := by
  classical
  set B : ι → Set A := fun i => Subtype.val ⁻¹' C i
  have hBu : (⋃ i, B i) = univ :=
    eq_univ_of_forall fun x =>
    let ⟨i, hi⟩ := mem_iUnion.1 (hA.ge x.2)
    mem_iUnion.2 ⟨i, hi⟩
  have hBd : Pairwise (Disjoint on B) := fun i j hij => (hd hij).preimage _
  have hBc : ∀ i, IsClosed (B i) := fun i => (hc i).preimage continuous_subtype_val
  have hBo : ∀ i, IsOpen (B i) := fun i => by
    rw [← isClosed_compl_iff, show (B i)ᶜ = ⋃ j ∈ ({i}ᶜ : Set ι), B j from ?_]
    · exact (Set.toFinite _).isClosed_biUnion fun j _ => hBc j
    ext x
    refine ⟨fun hx => ?_, fun hx hxi => ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hBu.ge (mem_univ x))
      exact mem_iUnion₂.2 ⟨j, fun e => hx (e ▸ hj), hj⟩
    · obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hx
      exact disjoint_left.1 (hBd hji) hj hxi
  have hex : ∀ i, ∃ b, HasEulerChar (B i) b := fun i => by
    have : IsEmpty ↥(B i ∩ (B i)ᶜ) := (isEmpty_subtype _).2 fun x hx => hx.2 hx.1
    exact HasEulerChar.exists_of_cover (hBo i) (hBc i).isOpen_compl (union_compl_self _) ha
      hasEulerChar_of_isEmpty
  choose w hw using hex
  have hCB : ∀ i, HasEulerChar (C i) (w i) := fun i => (hw i).of_homeomorph
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hA.le (mem_iUnion.2 ⟨i, x.2⟩)⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hu := HasEulerChar.iUnion_sum B hBo Finset.univ (fun i _ j _ hij => hBd hij) w
    fun i _ => hw i
  rw [show (⋃ i ∈ Finset.univ, B i) = univ by rw [← hBu]; simp] at hu
  rw [Finset.sum_congr rfl fun i _ => (hCB i).eulerCharacteristic_eq]
  exact (hu.of_homeomorph (Homeomorph.Set.univ A)).unique ha

namespace Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {P P' : Piece N}
  {φ : N → ℂ} {ε : ℝ}

/-- The parts of the edge of an admissible cut have the Euler characteristics of `R₊`, `R₋` and
the sheet together. -/
theorem IsAdmissibleWidth.exists_hasEulerChar_cut (hφ : P.IsSheet φ)
    (h : P.IsAdmissibleWidth φ ε) (o : ManifoldOrientation (𝓡 3) N) :
    ∃ r r' s : ℤ, HasEulerChar P.rPlus r ∧ HasEulerChar P.rMinus r' ∧
      HasEulerChar (P.sheet φ) s ∧
      HasEulerChar ↥{z | P.cutHeight φ ε z = 0 ∧ 0 ≤ P.cutSign φ z} (r + s) ∧
      HasEulerChar ↥{z | P.cutHeight φ ε z = 0 ∧ P.cutSign φ z ≤ 0} (r' + s) := by
  obtain ⟨ε₀, hε₀, r, r', s, hr, hr', hs, hsmall⟩ := hφ.exists_hasEulerChar_cut o
  set δ := min ε ε₀
  obtain ⟨hp, hm⟩ := hsmall δ ⟨lt_min h.1 hε₀, min_le_right _ _⟩
  obtain ⟨e, -, hedge, hsign, -⟩ := h.exists_homeomorph hφ ⟨lt_min h.1 hε₀, min_le_left ε ε₀⟩
  have hz : ∀ x, P.cutHeight φ δ (e x) = 0 ↔ P.cutHeight φ ε x = 0 := fun x => by
    have hiff := e.injective.mem_set_image (s := {y | P.cutHeight φ ε y = 0}) (a := x)
    rwa [hedge] at hiff
  have key : ∀ q : ℝ → Prop, (∀ a b : ℝ, (0 < a ↔ 0 < b) → (a = 0 ↔ b = 0) → (q a ↔ q b)) →
      e '' {z | P.cutHeight φ ε z = 0 ∧ q (P.cutSign φ z)} =
        {z | P.cutHeight φ δ z = 0 ∧ q (P.cutSign φ z)} := fun q hq => by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hqx⟩, rfl⟩
      exact ⟨(hz x).2 hx, (hq _ _ (hsign x hx).1 (hsign x hx).2).2 hqx⟩
    · rintro ⟨hy, hqy⟩
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, ⟨(hz x).1 hy, (hq _ _ (hsign x ((hz x).1 hy)).1 (hsign x ((hz x).1 hy)).2).1 hqy⟩,
        rfl⟩
  refine ⟨r, r', s, hr, hr', hs, hp.of_homeomorph ?_, hm.of_homeomorph ?_⟩
  · exact ((e.image _).trans (Homeomorph.setCongr (key (fun a => 0 ≤ a) fun a b h₁ h₂ => by
      simp only [le_iff_lt_or_eq, @eq_comm _ (0 : ℝ), h₁, h₂]))).symm
  · exact ((e.image _).trans (Homeomorph.setCongr (key (fun a => a ≤ 0) fun a b h₁ _ => by
      simp only [← not_lt, h₁]))).symm

/-- The two parts of the edge of a cut gain the Euler characteristic of the sheet. -/
theorem IsAdmissibleWidth.eulerCharacteristic_cut (hφ : P.IsSheet φ)
    (h : P.IsAdmissibleWidth φ ε) (o : ManifoldOrientation (𝓡 3) N) :
    eulerCharacteristic {z | P.cutHeight φ ε z = 0 ∧ 0 ≤ P.cutSign φ z} =
        eulerCharacteristic P.rPlus + eulerCharacteristic (P.sheet φ) ∧
      eulerCharacteristic {z | P.cutHeight φ ε z = 0 ∧ P.cutSign φ z ≤ 0} =
        eulerCharacteristic P.rMinus + eulerCharacteristic (P.sheet φ) := by
  obtain ⟨r, r', s, hr, hr', hs, hp, hm⟩ := h.exists_hasEulerChar_cut hφ o
  exact ⟨by rw [hp.eulerCharacteristic_eq, hr.eulerCharacteristic_eq, hs.eulerCharacteristic_eq],
    by rw [hm.eulerCharacteristic_eq, hr'.eulerCharacteristic_eq, hs.eulerCharacteristic_eq]⟩

/-- The parts of the edges of all children of one width have in total the Euler characteristics
of `R₊`, `R₋` and the sheet together. -/
theorem sum_eulerCharacteristic_children (hφ : P.IsSheet φ) (h : P.IsAdmissibleWidth φ ε)
    (o : ManifoldOrientation (𝓡 3) N) {m : ℕ} {Q : Fin m → Piece N}
    (hQ : ∀ i, P.IsChildOfWidth φ ε (Q i)) (hd : Pairwise (Disjoint on fun i => (Q i).side))
    (hcover : ⋃ i, (Q i).side = {x | 0 ≤ P.cutHeight φ ε x}) :
    ∑ i, eulerCharacteristic (Q i).rPlus =
        eulerCharacteristic P.rPlus + eulerCharacteristic (P.sheet φ) ∧
      ∑ i, eulerCharacteristic (Q i).rMinus =
        eulerCharacteristic P.rMinus + eulerCharacteristic (P.sheet φ) := by
  obtain ⟨r, r', s, hr, hr', hs, hp, hm⟩ := h.exists_hasEulerChar_cut hφ o
  rw [hr.eulerCharacteristic_eq, hr'.eulerCharacteristic_eq, hs.eulerCharacteristic_eq]
  have hunion : ∀ q : ℝ → Prop, ⋃ i, (Q i).edge ∩ {x | q (P.cutSign φ x)} =
      {x | P.cutHeight φ ε x = 0 ∧ q (P.cutSign φ x)} := fun q => by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun ⟨i, hx, hq⟩ => ⟨((hQ i).edge_eq.le hx).2, hq⟩, fun ⟨hx, hq⟩ => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.ge (show 0 ≤ P.cutHeight φ ε x from hx.ge))
    exact ⟨i, (hQ i).edge_eq.ge ⟨hi, hx⟩, hq⟩
  refine ⟨sum_eulerCharacteristic_of_isClosed (fun i => (Q i).isCompact_rPlus.isClosed)
      (fun i j hij => (hd hij).mono (fun x hx => hx.1.ge) fun x hx => hx.1.ge) ?_ hp,
    sum_eulerCharacteristic_of_isClosed (fun i => (Q i).isCompact_rMinus.isClosed)
      (fun i j hij => (hd hij).mono (fun x hx => hx.1.ge) fun x hx => hx.1.ge) ?_ hm⟩
  · rw [iUnion_congr fun i => (hQ i).rPlus_eq]
    exact hunion fun a => 0 ≤ a
  · rw [iUnion_congr fun i => (hQ i).rMinus_eq]
    exact hunion fun a => a ≤ 0

omit [SigmaCompactSpace N] in
/-- If every component of the sheet meets the edge, spheres in a child bound balls in it. -/
theorem IsChildOfWidth.spheresBoundBalls (hφ : P.IsSheet φ) (hc : P.IsChildOfWidth φ ε P')
    (hm : P.MeetsEdge φ) (hb : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) :
    Chartwise.SpheresBoundBalls {x | 0 < P'.height x} := by
  refine hb.of_escape (fun x (hx : 0 < P'.height x) => (hc.side_subset hx.le).1) fun y hy hyO => ?_
  obtain ⟨hh, -⟩ := hc.1.2 ε ⟨hc.1.1, le_rfl⟩
  set f := P.cutHeight φ ε
  set O : Set N := {x | 0 < P'.height x}
  have hOf : ∀ x ∈ O, 0 < f x := fun x (hx : 0 < P'.height x) => by
    rwa [show f x = P'.height x from (hc.height_eq hx.le).symm]
  -- from below the cut one gets to the edge
  have hlow : ∀ w, 0 ≤ P.height w → f w ≤ 0 →
      ∃ C : Set N, IsPreconnected C ∧ w ∈ C ∧ Disjoint C O ∧ ∃ z ∈ C, P.height z = 0 := by
    intro w hw hfw
    obtain ⟨z, hz, hze⟩ := hc.1.inter_nonempty hφ hw hfw
    set K := connectedComponentIn {u | 0 ≤ P.height u ∧ f u ≤ 0} w
    have hK : Disjoint K O := disjoint_left.2 fun u hu huO =>
      (hOf u huO).not_ge (connectedComponentIn_subset _ _ hu).2
    rcases hze with hze | hze
    · exact ⟨K, isPreconnected_connectedComponentIn, mem_connectedComponentIn ⟨hw, hfw⟩, hK,
        z, hz, hze⟩
    obtain ⟨u, hu, hue⟩ := hm z hze
    refine ⟨K ∪ connectedComponentIn (P.sheet φ) z, isPreconnected_connectedComponentIn.union z hz
      (mem_connectedComponentIn hze) isPreconnected_connectedComponentIn,
      .inl (mem_connectedComponentIn ⟨hw, hfw⟩), disjoint_union_left.2 ⟨hK, ?_⟩, u, .inr hu, hue⟩
    exact disjoint_left.2 fun v hv hvO =>
      (hc.side_subset (show 0 ≤ P'.height v from hvO.le)).2 (connectedComponentIn_subset _ _ hv)
  rcases le_or_gt (f y) 0 with hfy | hfy
  · exact hlow y hy.le hfy
  have hyP' : y ∉ P'.side := fun hys => hyO (show 0 < P'.height y by rwa [hc.height_eq hys])
  set X := {u | 0 ≤ f u}
  set C := connectedComponentIn X y
  obtain ⟨x₀, hx₀, hside⟩ := hc.2.1
  have hCside : Disjoint C P'.side := disjoint_left.2 fun u hu hus => hyP' <| by
    rw [hside, connectedComponentIn_eq (hside.le hus), ← connectedComponentIn_eq hu]
    exact mem_connectedComponentIn hfy.le
  obtain ⟨w, hw, hfw⟩ : ∃ w ∈ C, f w ≤ 0 := by
    by_contra! hne
    have := hh.locallyPathConnectedSpace
    have hcl : IsClosed C := by
      rw [show C = _ from connectedComponentIn_eq_image (show y ∈ X from hfy.le)]
      exact hh.isCompact.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _
        isClosed_connectedComponent
    have hop : IsOpen C := by
      obtain ⟨U, hU, hUc⟩ := isOpen_induced_iff.1
        (isOpen_connectedComponent (x := (⟨y, hfy.le⟩ : X)))
      rw [show C = U ∩ {u | 0 < f u} from ?_]
      · exact hU.inter (isOpen_lt continuous_const hh.contMDiff.continuous)
      ext u
      refine ⟨fun hu => ⟨?_, hne u hu⟩, fun ⟨hu, hfu⟩ => ?_⟩
      · rw [show C = _ from connectedComponentIn_eq_image (show y ∈ X from hfy.le), ← hUc] at hu
        obtain ⟨a, ha, rfl⟩ := hu
        exact ha
      · rw [show C = _ from connectedComponentIn_eq_image (show y ∈ X from hfy.le), ← hUc]
        exact ⟨⟨u, (show 0 < f u from hfu).le⟩, hu, rfl⟩
    have hsub := P.isConnected.2.subset_isClopen ⟨hcl, hop⟩
      ⟨y, hy.le, mem_connectedComponentIn hfy.le⟩
    obtain ⟨a, ha⟩ := P'.isConnected.nonempty
    exact disjoint_left.1 hCside (hsub (show 0 ≤ P.height a from (hc.side_subset ha).1.le)) ha
  obtain ⟨K, hK, hwK, hKO, z, hz, hz0⟩ :=
    hlow w (P.cutHeight_nonneg_subset hc.1.1 (connectedComponentIn_subset X y hw)).1.le hfw
  exact ⟨C ∪ K, isPreconnected_connectedComponentIn.union w hw hwK hK,
    .inl (mem_connectedComponentIn hfy.le),
    disjoint_union_left.2 ⟨hCside.mono_right fun u (hu : 0 < P'.height u) => hu.le, hKO⟩,
    z, .inr hz, hz0⟩

end Sutured.Piece

end Canon

end
