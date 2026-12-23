/-
The boundary circles of a domain cut by an odd function, sorted by the involution.
-/
import Canon.Lemmas.Bordism.SurfaceType
import Canon.Lemmas.Surface.BoundaryGluing.Defs
import Canon.Lemmas.Topology.CircleInvolutionFamily

/-!
# The boundary circles of a domain cut by an odd function

Let `τ` be a continuous involution without fixed points of a Hausdorff space `F`, and `φ` a
continuous odd function: `φ ∘ τ = -φ`.  Let `W` be a two-dimensional bordism from the empty
manifold to `L` with an injective map `j : W → F` whose restriction to the boundary is an
embedding `b` of `L`, and suppose that `φ` takes only the values `0` and `1` on the image of `b`
and that `τ` carries the part of this image on which `φ = 0` into the image.  (This is the
situation of `Surface.exists_bordism_oddCut`: the boundary of the domain `{φ ≥ 0, f ≤ c}`
consists of the zero circles of `φ` and of the level circles on which `φ = 1`.)

The function `φ` is constant on each circle of `L`.  The circles on which it vanishes are
permuted by `τ`, so they can be parametrised compatibly with `τ`
(`Circle.exists_fold_tube_of_involution`): `τ` is the antipodal map on the *folded* circles and
exchanges the two circles of each *tube*, parameter to parameter.  The other circles are *free*.
Pulled back to `W`, these parametrisations are the boundary circles of `W` in the form of
`Surface.IsCircleGluing`: for a map `p` on `F` whose fibres are the orbits of `τ`, the map
`p ∘ j` glues the boundary circles of `W`.

## Main results

* `Surface.OddCut.exists_gluingCircles`: the folded circles, the tubes and the free circles of
  the boundary of `W`.
* `Surface.OddCut.isCircleGluing_comp`: the map `p ∘ j` glues them.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

namespace Surface.OddCut

variable {F : Type*} [TopologicalSpace F] [T2Space F]
  {L : ClosedOrientedManifold 1} {b : L.carrier → F} {τ : F → F} {φ : F → ℝ}

/-- A continuous map into the image of an injective continuous map `b` of a closed one-manifold
lifts to a continuous map into the manifold. -/
theorem exists_continuous_lift (hb : Continuous b) (hbi : Injective b)
    {X : Type*} [TopologicalSpace X] {u : X → F} (hu : Continuous u)
    (hub : ∀ x, u x ∈ range b) : ∃ v : X → L.carrier, Continuous v ∧ ∀ x, b (v x) = u x := by
  have hemb : Topology.IsClosedEmbedding b := hb.isClosedEmbedding hbi
  choose v hv using hub
  refine ⟨v, hemb.isInducing.continuous_iff.2 ?_, hv⟩
  have h : b ∘ v = u := funext hv
  rw [h]
  exact hu

omit [T2Space F] in
/-- A continuous function with values `0` and `1` on the image of a closed one-manifold is
constant on each circle of it. -/
theorem apply_param_eq (hb : Continuous b) (hφ : Continuous φ)
    (h01 : ∀ y, φ (b y) = 0 ∨ φ (b y) = 1) (k : ConnectedComponents L.carrier) (z : Circle) :
    φ (b (L.param k z)) = φ (b (L.param k 1)) := by
  have hcont : Continuous fun z : Circle => φ (b (L.param k z)) :=
    hφ.comp (hb.comp (L.param k).continuous)
  have hpre : IsPreconnected (range fun z : Circle => φ (b (L.param k z))) :=
    isPreconnected_range hcont
  by_contra hne
  have hmem : (1 / 2 : ℝ) ∈ range fun z : Circle => φ (b (L.param k z)) := by
    rcases h01 (L.param k z) with h0 | h1 <;> rcases h01 (L.param k 1) with h0' | h1'
    · exact absurd (h0.trans h0'.symm) hne
    · refine hpre.Icc_subset ⟨z, rfl⟩ ⟨1, rfl⟩ ?_
      show _ ∈ Icc (φ (b (L.param k z))) (φ (b (L.param k 1)))
      rw [h0, h1']
      constructor <;> norm_num
    · refine hpre.Icc_subset ⟨1, rfl⟩ ⟨z, rfl⟩ ?_
      show _ ∈ Icc (φ (b (L.param k 1))) (φ (b (L.param k z)))
      rw [h0', h1]
      constructor <;> norm_num
    · exact absurd (h1.trans h1'.symm) hne
  obtain ⟨w, hw⟩ := hmem
  have hw' : φ (b (L.param k w)) = 1 / 2 := hw
  rcases h01 (L.param k w) with h | h <;> rw [h] at hw' <;> norm_num at hw'

variable {W : BordismB (ClosedOrientedManifold.empty 1) L} {j : W.carrier → F}

/-- **Circles of the boundary of a bordism, from circles in the ambient space.**  Let the map
`j` restrict on the boundary of the bordism `W` to the embedding `b` of `L`.  A family `G` of embedded circles of the ambient space, the circle `G k` having the same image as
the circle `idx k` of `L` for an injective numbering `idx`, is the image under `j` of a family
of pairwise disjoint embedded circles of `W`, which consist of points without a planar
neighbourhood, and which cover the boundary if every circle of `L` is numbered. -/
theorem exists_lift_circles (hb : Continuous b) (hbi : Injective b)
    (hjb : ∀ y, j (Colouring.outMap W y) = b y) {κ : Type*} {G : κ → Circle → F}
    {idx : κ → ConnectedComponents L.carrier} (hidx : Injective idx)
    (hGc : ∀ k, Continuous (G k)) (hGi : ∀ k, Injective (G k))
    (hGr : ∀ k, range (G k) = range fun z => b (L.param (idx k) z)) :
    ∃ Γ : κ → Circle → W.carrier, (∀ k, Continuous (Γ k)) ∧ (∀ k, Injective (Γ k)) ∧
      (∀ k z, ¬ IsPlanarAt (Γ k z)) ∧
      (Pairwise fun k l => Disjoint (range (Γ k)) (range (Γ l))) ∧
      (∀ k z, j (Γ k z) = G k z) ∧
      (Surjective idx → ∀ y, ∃ k z, Colouring.outMap W y = Γ k z) := by
  have hmem : ∀ k z, ∃ w, b (L.param (idx k) w) = G k z := fun k z => by
    have h1 : G k z ∈ range fun z => b (L.param (idx k) z) := hGr k ▸ mem_range_self z
    exact h1
  have hlift : ∀ k, ∃ u : Circle → L.carrier, Continuous u ∧ ∀ z, b (u z) = G k z := fun k =>
    exists_continuous_lift hb hbi (hGc k) fun z => by
      obtain ⟨w, hw⟩ := hmem k z
      exact ⟨_, hw⟩
  choose u huc hu using hlift
  have hjΓ : ∀ k z, j (Colouring.outMap W (u k z)) = G k z := fun k z => by rw [hjb, hu]
  refine ⟨fun k z => Colouring.outMap W (u k z),
    fun k => (Colouring.outMap W).continuous.comp (huc k), fun k z w h => hGi k ?_,
    fun k z => (not_isPlanarAt_iff W _).2 (Or.inr ⟨_, rfl⟩),
    fun k l hkl => Set.disjoint_left.2 fun x hx hx' => ?_, hjΓ, fun hs y => ?_⟩
  · rw [← hjΓ, ← hjΓ]
    exact congrArg j h
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨w, hw⟩ := hx'
    have h1 : G l w = G k z := by
      rw [← hjΓ, ← hjΓ]
      exact congrArg j hw
    obtain ⟨z', hz'⟩ := hmem k z
    obtain ⟨w', hw'⟩ := hmem l w
    have h2 := congrArg ConnectedComponents.mk (hbi (hz'.trans (h1.symm.trans hw'.symm)))
    rw [L.mk_param, L.mk_param] at h2
    exact hkl (hidx h2)
  · obtain ⟨⟨c, z₀⟩, rfl⟩ := L.bijective_param.2 y
    obtain ⟨k, rfl⟩ := hs c
    have h1 : b (L.param (idx k) z₀) ∈ range (G k) := (hGr k).symm ▸ mem_range_self z₀
    obtain ⟨z, hz⟩ := h1
    refine ⟨k, z, ?_⟩
    have h2 : b (u k z) = b (L.param (idx k) z₀) := by rw [hu, hz]
    show Colouring.outMap W (L.param (idx k) z₀) = Colouring.outMap W (u k z)
    rw [hbi h2]

/-- **The boundary circles of a domain cut by an odd function.**  Let the map `j` restrict
on the boundary of the bordism `W` to the embedding `b` of `L`, let `φ` be an odd
function for the free involution `τ` with values `0` and `1` on the image of `b`, and let `τ`
carry the part `φ = 0` of this image into the image.  Then the boundary circles of `W` are `a`
folded circles, on which `τ ∘ j` is `j` at the antipodal point, `b'` tubes, whose two circles
are exchanged by `τ`, and `d` free circles, on which `φ ∘ j = 1`. -/
theorem exists_gluingCircles (hb : Continuous b) (hbi : Injective b)
    (hjb : ∀ y, j (Colouring.outMap W y) = b y) (hτ : Continuous τ) (hinv : ∀ x, τ (τ x) = x)
    (hfree : ∀ x, τ x ≠ x) (hφ : Continuous φ) (hanti : ∀ x, φ (τ x) = -φ x)
    (h01 : ∀ y, φ (b y) = 0 ∨ φ (b y) = 1) (hτb : ∀ y, φ (b y) = 0 → τ (b y) ∈ range b) :
    ∃ (a b' d : ℕ) (γfold : Fin a → Circle → W.carrier)
      (γtube : Fin b' → Bool → Circle → W.carrier) (γfree : Fin d → Circle → W.carrier),
      Fintype.card (ConnectedComponents L.carrier) = a + 2 * b' + d ∧
      (∀ k, Continuous (gluingCircles γfold γtube γfree k)) ∧
      (∀ k, Injective (gluingCircles γfold γtube γfree k)) ∧
      (∀ k z, ¬ IsPlanarAt (gluingCircles γfold γtube γfree k z)) ∧
      (Pairwise fun k l => Disjoint (range (gluingCircles γfold γtube γfree k))
        (range (gluingCircles γfold γtube γfree l))) ∧
      (∀ y, ∃ k z, Colouring.outMap W y = gluingCircles γfold γtube γfree k z) ∧
      (∀ i z, φ (j (γfold i z)) = 0 ∧ τ (j (γfold i z)) = j (γfold i (-z))) ∧
      (∀ i s z, φ (j (γtube i s z)) = 0 ∧ τ (j (γtube i s z)) = j (γtube i (!s) z)) ∧
      ∀ i z, φ (j (γfree i z)) = 1 := by
  classical
  -- the circles in `F`, those over the zero set and the others
  let ι := {k : ConnectedComponents L.carrier // φ (b (L.param k 1)) = 0}
  let ι' := {k : ConnectedComponents L.carrier // ¬ φ (b (L.param k 1)) = 0}
  set c : ConnectedComponents L.carrier → Circle → F := fun k z => b (L.param k z) with hc
  have hcc : ∀ k, Continuous (c k) := fun k => hb.comp (L.param k).continuous
  have hci : ∀ k, Injective (c k) := fun k => hbi.comp (L.isParam_param k).injective
  have hcd : ∀ k l z w, c k z = c l w → k = l := by
    intro k l z w h
    have h1 := congrArg ConnectedComponents.mk (hbi h)
    rwa [L.mk_param, L.mk_param] at h1
  have hφc : ∀ k z, φ (c k z) = φ (b (L.param k 1)) := fun k z => apply_param_eq hb hφ h01 k z
  -- the involution maps the circles over the zero set among themselves
  have hmaps : ∀ (k : ι) (z : Circle), τ (c k.1 z) ∈ ⋃ l : ι, range (c l.1) := by
    intro k z
    obtain ⟨y, hy⟩ := hτb (L.param k.1 z) ((hφc k.1 z).trans k.2)
    obtain ⟨⟨l, w⟩, rfl⟩ := L.bijective_param.2 y
    have hl : φ (b (L.param l 1)) = 0 := by
      rw [← hφc l w]
      show φ (b (L.param l w)) = 0
      rw [hy, hanti, hφc k.1 z, k.2, neg_zero]
    exact mem_iUnion.2 ⟨⟨l, hl⟩, w, hy⟩
  obtain ⟨a, b', e, γ, hγc, hγi, hγr, hfold, htube⟩ :=
    Circle.exists_fold_tube_of_involution hτ hinv hfree (ι := ι) (c := fun k => c k.1)
      (fun k => hcc k.1) (fun k => hci k.1)
      (fun k l hkl => Set.disjoint_left.2 fun x hx hx' => by
        obtain ⟨z, rfl⟩ := hx
        obtain ⟨w, hw⟩ := hx'
        exact hkl (Subtype.ext (hcd _ _ _ _ hw.symm))) hmaps
  -- the numbering of all the circles
  let ed : Fin (Fintype.card ι') ≃ ι' := (Fintype.equivFin ι').symm
  let E : Fin a ⊕ (Fin b' × Bool) ⊕ Fin (Fintype.card ι') ≃ ConnectedComponents L.carrier :=
    (Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr e ed).trans
      (Equiv.sumCompl fun k : ConnectedComponents L.carrier => φ (b (L.param k 1)) = 0))
  let G : Fin a ⊕ (Fin b' × Bool) ⊕ Fin (Fintype.card ι') → Circle → F :=
    Sum.elim (fun i => γ (e (Sum.inl i)))
      (Sum.elim (fun p => γ (e (Sum.inr p))) fun i => c (ed i).1)
  have hGc : ∀ k, Continuous (G k) := by
    rintro (i | p | i)
    · exact hγc _
    · exact hγc _
    · exact hcc _
  have hGi : ∀ k, Injective (G k) := by
    rintro (i | p | i)
    · exact hγi _
    · exact hγi _
    · exact hci _
  have hGr : ∀ k, range (G k) = range fun z => b (L.param (E k) z) := by
    rintro (i | p | i)
    · exact hγr _
    · exact hγr _
    · rfl
  obtain ⟨Γ, hΓc, hΓi, hΓp, hΓd, hjΓ, hΓs⟩ :=
    exists_lift_circles hb hbi hjb E.injective hGc hGi hGr
  have hΓeq : gluingCircles (fun i => Γ (Sum.inl i)) (fun i s => Γ (Sum.inr (Sum.inl (i, s))))
      (fun i => Γ (Sum.inr (Sum.inr i))) = Γ := by
    funext k
    rcases k with i | p | i <;> rfl
  -- the values of `φ` on the circles
  have hφγ : ∀ (k : ι) (z : Circle), φ (γ k z) = 0 := by
    intro k z
    have h1 : γ k z ∈ range (c k.1) := hγr k ▸ mem_range_self z
    obtain ⟨w, hw⟩ := h1
    rw [← hw, hφc]
    exact k.2
  refine ⟨a, b', Fintype.card ι', fun i => Γ (Sum.inl i),
    fun i s => Γ (Sum.inr (Sum.inl (i, s))), fun i => Γ (Sum.inr (Sum.inr i)), ?_, ?_, ?_, ?_,
    ?_, ?_, fun i z => ⟨?_, ?_⟩, fun i s z => ⟨?_, ?_⟩, fun i z => ?_⟩
  · rw [← Fintype.card_congr E]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  · rw [hΓeq]; exact hΓc
  · rw [hΓeq]; exact hΓi
  · rw [hΓeq]; exact hΓp
  · rw [hΓeq]; exact hΓd
  · rw [hΓeq]; exact hΓs E.surjective
  · rw [hjΓ]; exact hφγ _ z
  · rw [hjΓ, hjΓ]; exact hfold i z
  · rw [hjΓ]; exact hφγ _ z
  · rw [hjΓ, hjΓ]; exact htube i s z
  · rw [hjΓ]
    show φ (c (ed i).1 z) = 1
    rw [hφc]
    exact (h01 _).resolve_left (ed i).2

omit [T2Space F] in
/-- **Gluing the boundary circles of a domain cut by an odd function.**  Let `p` be a continuous
map whose fibres are the orbits of the involution `τ`, and `j` a continuous injective map from
the bordism `W` on which the odd function `φ` is nonnegative, vanishing at boundary points only.
If the boundary of `W` consists of folded circles, tubes and free circles as in
`Surface.OddCut.exists_gluingCircles`, then `p ∘ j` glues them: it identifies the antipodal
points of each folded circle and the two circles of each tube, and nothing else. -/
theorem isCircleGluing_comp {M : Type*} [TopologicalSpace M] {p : F → M} (hp : Continuous p)
    (hpτ : ∀ x, p (τ x) = p x) (hfib : ∀ x y, p x = p y → y = x ∨ y = τ x)
    (hj : Continuous j) (hji : Injective j) (hanti : ∀ x, φ (τ x) = -φ x)
    (hjφ : ∀ w, 0 ≤ φ (j w)) (hzero : ∀ w, φ (j w) = 0 → ∃ y, w = Colouring.outMap W y)
    {a b' d : ℕ} {γfold : Fin a → Circle → W.carrier}
    {γtube : Fin b' → Bool → Circle → W.carrier} {γfree : Fin d → Circle → W.carrier}
    (hγc : ∀ k, Continuous (gluingCircles γfold γtube γfree k))
    (hγi : ∀ k, Injective (gluingCircles γfold γtube γfree k))
    (hγp : ∀ k z, ¬ IsPlanarAt (gluingCircles γfold γtube γfree k z))
    (hγd : Pairwise fun k l => Disjoint (range (gluingCircles γfold γtube γfree k))
      (range (gluingCircles γfold γtube γfree l)))
    (hγs : ∀ y, ∃ k z, Colouring.outMap W y = gluingCircles γfold γtube γfree k z)
    (hfold : ∀ i z, φ (j (γfold i z)) = 0 ∧ τ (j (γfold i z)) = j (γfold i (-z)))
    (htube : ∀ i s z, φ (j (γtube i s z)) = 0 ∧ τ (j (γtube i s z)) = j (γtube i (!s) z))
    (hfreeφ : ∀ i z, φ (j (γfree i z)) = 1) :
    IsCircleGluing γfold γtube γfree (p ∘ j) where
  continuous_circle := hγc
  injective_circle := hγi
  not_isPlanarAt := hγp
  pairwise_disjoint := hγd
  continuous := hp.comp hj
  eq_iff x y := by
    constructor
    · intro h
      rcases hfib _ _ h with h1 | h1
      · exact Or.inl (hji h1).symm
      · have hx : φ (j x) = 0 := by
          have h2 := hjφ y
          rw [h1, hanti] at h2
          linarith [hjφ x]
        obtain ⟨y₀, rfl⟩ := hzero x hx
        obtain ⟨k, z, hk⟩ := hγs y₀
        rw [hk] at hx h1 ⊢
        rcases k with i | ⟨i, s⟩ | i
        · refine Or.inr (Or.inl ⟨i, z, rfl, hji ?_⟩)
          rw [h1]
          exact (hfold i z).2
        · refine Or.inr (Or.inr ⟨i, s, z, rfl, hji ?_⟩)
          rw [h1]
          exact (htube i s z).2
        · have h3 := hfreeφ i z
          rw [show γfree i z = gluingCircles γfold γtube γfree (Sum.inr (Sum.inr i)) z from rfl,
            hx] at h3
          norm_num at h3
    · rintro (rfl | ⟨i, z, rfl, rfl⟩ | ⟨i, s, z, rfl, rfl⟩)
      · rfl
      · show p (j (γfold i z)) = p (j (γfold i (-z)))
        rw [← (hfold i z).2, hpτ]
      · show p (j (γtube i s z)) = p (j (γtube i (!s) z))
        rw [← (htube i s z).2, hpτ]

end Surface.OddCut
