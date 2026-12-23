import Canon.Other.Proofs.Lemmas.Manifold.ClosedSignature
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureBallFree
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureCocycle
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureDotted
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureOrientation
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignaturePeriods
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.SignatureWedge
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FlatResidue
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SignatureReduction

/-!
# The signature of a manifold with a Kirby diagram

A class of a closed four-manifold with a Kirby diagram has a representative that vanishes near the
wedge of circles of the 3- and 4-handles. Its values on the loops near the boundary of the dotted
ball give numbers on the components, killed by the rows of the dotted components in the linking
matrix; every such vector occurs, and the cup form becomes the linking form. So the signature of
the manifold is that of the linking matrix.

## Main results

* `Canon.SpatialFramedLink.IsKirbyDiagram.hasSignature`
* `Canon.SpatialFramedLink.IsKirbyDiagram.hasSignature_iff`
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix Real
open Set Metric Function Matrix

namespace Canon

open Link BoxCochain IntegralForm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {F : SpatialFramedLink} {S : Finset (Fin F.numComponents)}
  {o : ManifoldOrientation (𝓡 4) M}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : EuclideanSpace ℝ (Fin 4) → M} {σ : {i // i ∉ S} → ℂ × ℂ → M}

namespace SpatialFramedLink.IsHandlebodyEmbedding

/-- A cocycle vanishing outside a piece has the form of some numbers killed by the rows of the
dotted components. -/
private theorem exists_boxForm [T2Space M] (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ)
    (h0 : ∀ i ∈ S, F.framingNumber i = 0) {ε r R : ℝ} (hε : 0 < ε) (hr : 1 < r) (hR : 0 ≤ R)
    (ha : Disjoint (thickening ε (F.toLink.pushedDiscs S Δ)) (F.toLink.tubeCone S τ R))
    {y : SingularSimplex M 2 → ℝ} (hy : y ∈ relativeTwoCocycles (∅ : Set M))
    (hyV : ∀ s : SingularSimplex M 2, range s ⊆ (F.toLink.keptSet S Δ ψ σ ε r R)ᶜ → y s = 0) :
    ∃ d : Fin F.numComponents → ℝ,
      (∀ i ∈ S, ((F.linkingMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ d) i = 0) ∧ h.HasBoxForm y d := by
  obtain ⟨G, hG⟩ := Link.exists_coboundaryOne_eq_of_dottedBall h.discs
    (comp_mem_relativeTwoCocycles hy h.ballMap)
  have hfree := h.isClosedOn_freeRegion hε hr ha hyV hG
  obtain ⟨hc1, hc2⟩ := collarRadius_mem hr
  obtain ⟨ρ, hρ⟩ := exists_between hc2
  obtain ⟨d, hd⟩ :=
    F.toLink.exists_eq_sum_linkingNumber_freeRegion h.tubes.1 hc1.le hρ hR hfree
  refine ⟨d, fun i hi => ?_, h.hasBoxForm_of_values hε hr hR ha hρ hy hyV hG hd⟩
  set O : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋂ j ∈ Finset.univ \ S, (τ j '' (univ ×ˢ closedBall 0 (R + 2)))ᶜ
  have hO : IsOpen O := isOpen_biInter_finset fun j _ =>
    (h.tubes.1.isCompact_closedTube j (R + 2)).isClosed.isOpen_compl
  have hiO : range (F.curve i) ⊆ O := by
    rintro _ ⟨t, rfl⟩
    refine mem_iInter₂.2 fun j hj ⟨p, _, hp⟩ => (Finset.mem_sdiff.1 hj).2 ?_
    exact (h.tubes.1.eq_imp j i p (t, 0) (hp.trans (h.tubes.1.core i t).symm)).1 ▸ hi
  obtain ⟨γ, hγc, hγp, hγO, hγ, hlk, hzero⟩ := SpatialFramedLink.exists_parallelLoop h.discs hi
    (h0 i hi) hO hiO hε ⟨half_lt.trans (hc1.trans hρ.1), hρ.2⟩
  have hmem : ∀ t, ρ • (toSphereThree (γ t)).1 ∈ F.toLink.dottedBall S Δ := fun t =>
    smul_toSphereThree_mem_dottedBall ⟨half_lt.trans (hc1.trans hρ.1), hρ.2⟩ fun hm => by
      obtain ⟨l, s, hs⟩ := mem_iUnion.1 hm
      exact (hγ l).apply_ne t s hs.symm
  obtain ⟨g, hg⟩ := SpinBall.exists_continuousMap_circle (S := Unit)
    (Y := ↥(F.toLink.dottedBall S Δ))
    ⟨fun x => ⟨_, hmem x.2⟩, ((continuous_subtype_val.comp (continuous_toSphereThree.comp
      (hγc.comp continuous_snd))).const_smul ρ).subtype_mk _⟩
    fun _ t => Subtype.ext (congrArg (fun v => ρ • (toSphereThree v).1) (hγp t))
  let p : C(Circle, ↥(F.toLink.dottedBall S Δ)) := g.comp ⟨fun z => ((), z), by fun_prop⟩
  have hp : ∀ t : ℝ, (p (Circle.exp (2 * π * t))).1 = ρ • (toSphereThree (γ t)).1 := fun t =>
    congrArg Subtype.val (hg () t)
  have e₁ := hd γ hγ hγc hγp (fun j hj t s z hz he => mem_iInter₂.1 (hγO t) j
    (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj⟩)
    ⟨(s, z), ⟨trivial, mem_closedBall_zero_iff.2 hz.le⟩, he.symm⟩) p hp
  have e₂ := hzero G (fun c hc => hfree c (chainsWithin_mono (fun x hx => Or.inl hx) hc)) p hp
  rw [e₂] at e₁
  rw [e₁]
  simp only [mulVec, dotProduct, Matrix.map_apply, hlk]

/-- Numbers killed by the rows of the dotted components are those of some cocycle. -/
private theorem exists_cocycle_boxForm [T2Space M] (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ)
    (h0 : ∀ i ∈ S, F.framingNumber i = 0) {d : Fin F.numComponents → ℝ}
    (hd : ∀ i ∈ S, ((F.linkingMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ d) i = 0) :
    ∃ y ∈ relativeTwoCocycles (∅ : Set M), h.HasBoxForm y d := by
  obtain ⟨hc1, hc2⟩ := collarRadius_mem (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨ρ, hρ⟩ := exists_between hc2
  obtain ⟨ε, hε, ha, G, hG, hval⟩ := SpatialFramedLink.exists_isClosedOn_freeRegion h.tubes h.discs
    h0 hd ⟨hc1.le, hc2⟩ (le_refl (0 : ℝ))
  obtain ⟨y, hy, hyV, hyG⟩ := h.exists_cocycle hε one_lt_two le_rfl ha hG
  refine ⟨y, hy, h.hasBoxForm_of_values hε one_lt_two le_rfl ha hρ hy hyV hyG
    fun γ hγ hc hp hout p hpe =>
      hval γ hγ hc hp (fun i hi t s z hz => hout i hi t s z ?_) ρ hρ p hpe⟩
  linarith

/-- On cocycles in box form the cup form is the linking form. -/
private theorem cupEvaluation_eq_dotProduct [T2Space M]
    (h : F.IsHandlebodyEmbedding S o τ Δ ψ σ) {c : singularChains M 4}
    (hc : IsFundamentalCycle o c) {y y' : SingularSimplex M 2 → ℝ}
    (hy : y ∈ relativeTwoCocycles (∅ : Set M)) (hy' : y' ∈ relativeTwoCocycles (∅ : Set M))
    {d d' : Fin F.numComponents → ℝ} (hyd : h.HasBoxForm y d) (hyd' : h.HasBoxForm y' d')
    (hd' : ∀ i ∈ S, ((F.linkingMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ d') i = 0) :
    cupEvaluation c y y' = d ⬝ᵥ (F.linkingMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ d' := by
  classical
  obtain ⟨V, -, hV, hXV, hcore, hyV, -, hbox⟩ := hyd
  obtain ⟨-, g, -, -, -, -, hnormal, -⟩ := hyd'
  set A := F.linkingMatrix.map (Int.cast : ℤ → ℝ)
  let e := (Fintype.equivFin {i // i ∉ S}).symm
  have hne : ∀ j, h.tubeSign j ≠ 0 := fun j => by
    rcases (h.linkingNumber_tubeMeridian j).1 with he | he <;> rw [he] <;> norm_num
  have hX : IsOpen (ψ '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ i)) := by
    rw [image_eq_range]
    exact h.isOpenEmbedding_ball.isOpen_range.union
      (isOpen_iUnion fun i => (h.isOpenEmbedding_handle i).isOpen_range)
  have hcocore : ∀ j, (ψ '' F.toLink.dottedBall S Δ ∪ ⋃ i, range (σ i)) ∩
      closure (h.handleBox h.tubeSign j '' {w | offCocorePair w = 0}) ⊆
        h.handleBox h.tubeSign j '' {w | offCocorePair w = 0} := by
    rintro j q ⟨hq, hcl⟩
    have hsub : ∀ x ∈ h.handleBox h.tubeSign j '' {w | offCocorePair w = 0},
        ∃ z, x = σ j (0, z) := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨(boxMap (h.tubeSign j) w).2, congrArg (σ j)
        (Prod.ext (boxMap_fst_eq_zero_iff.2 hw) rfl)⟩
    rcases hq with hq | hq
    · rw [image_eq_range] at hq
      obtain ⟨x, hx, hxs⟩ := mem_closure_iff.1 hcl _ h.isOpenEmbedding_ball.isOpen_range hq
      obtain ⟨z, rfl⟩ := hsub x hxs
      obtain ⟨w, hw⟩ := hx
      exact absurd ⟨w, w.2, hw⟩ (h.core_notMem j (0, z) (by simp))
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hq
      by_cases hij : i = j
      · subst hij
        by_cases hp : p.1 = 0
        · have hm : p ∈ range (boxMap (h.tubeSign i)) := by
            rw [range_boxMap (hne i)]; exact ⟨by simp [hp], trivial⟩
          obtain ⟨w, rfl⟩ := hm
          exact ⟨w, boxMap_fst_eq_zero_iff.1 hp, rfl⟩
        · obtain ⟨x, ⟨q, hq, rfl⟩, hxs⟩ := mem_closure_iff.1 hcl _
            ((h.isOpenEmbedding_handle i).isOpenMap {p | p.1 ≠ 0}
              (isOpen_ne.preimage continuous_fst)) ⟨p, hp, rfl⟩
          obtain ⟨z, hz⟩ := hsub _ hxs
          exact absurd (congrArg Prod.fst (h.handle_injective i i _ _ hz).2) hq
      · obtain ⟨x, ⟨q, rfl⟩, hxs⟩ := mem_closure_iff.1 hcl _
          (h.isOpenEmbedding_handle i).isOpen_range (mem_range_self p)
        obtain ⟨z, hz⟩ := hsub _ hxs
        exact absurd (h.handle_injective i j _ _ hz).1 hij
  have key := cupEvaluation_eq_sum_of_boxes (k := Fintype.card {i // i ∉ S})
    (β := fun m => h.handleBox h.tubeSign (e m)) (A := (∅ : Set M))
    (fun m => h.isOpenEmbedding_handleBox _ (hne _)) hX hV hXV (empty_subset _)
    (fun m => hcocore (e m)) (fun m => hcore (e m))
    (ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 4) (M := M) ▸ hc.1)
    (fun m => h.isNullAway_handleBox hc (e m)) hy hy' hyV
    (fun m => -(A *ᵥ d') (e m)) (fun m => -d (e m)) g
    (fun q hq => by
      obtain ⟨N, hN, hs⟩ := hnormal q hq
      refine ⟨N, hN, fun s hsN => (hs s hsN).trans ?_⟩
      rw [← e.sum_comp])
    (fun m => hbox (e m))
  rw [key]
  simp only [neg_mul_neg]
  have hS : ∑ i ∈ S, d i * (A *ᵥ d') i = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [hd' i hi, mul_zero]
  rw [e.sum_comp (fun i : {i // i ∉ S} => d i * (A *ᵥ d') i), dotProduct,
    ← Finset.sum_add_sum_compl S (fun i => d i * (A *ᵥ d') i), hS, zero_add]
  exact (Finset.sum_subtype Sᶜ (fun i => Finset.mem_compl) fun i => d i * (A *ᵥ d') i).symm

end SpatialFramedLink.IsHandlebodyEmbedding

/-- The signature of a closed four-manifold with a Kirby diagram is that of the linking matrix. -/
theorem SpatialFramedLink.IsKirbyDiagram.hasSignature [T2Space M] [CompactSpace M]
    (hK : F.IsKirbyDiagram S o) : HasSignature o (signature F.linkingMatrix) := by
  classical
  obtain ⟨h0, -, τ, Δ, ψ, σ, Γ, h, hΓ, hcov, -⟩ := hK
  obtain ⟨c, hc⟩ := exists_isFundamentalCycle (m := 3) (o := o)
  have hb : (𝓡 4).boundary M = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  set A := F.linkingMatrix.map (Int.cast : ℤ → ℝ)
  let e : Fin (F.restrictTo S).numComponents ↪ Fin F.numComponents :=
    (S.orderEmbOfFin rfl).toEmbedding
  have hext : (F.restrictTo S).IsExtension F e := fun i => ⟨rfl, rfl⟩
  have hmemS : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have hF0 : signature (F.restrictTo S).linkingMatrix = 0 :=
    signature_eq_zero_of_eq_zero (Matrix.ext fun i j => (hext.linkingMatrix_eq i j).symm.trans
      (linkingMatrix_eq_zero_of_isSpanningDiscs h.discs h0 (hmemS i) (hmemS j)))
  let Rel : relativeTwoCocycles ((𝓡 4).boundary M) → (Fin F.numComponents → ℝ) → Prop :=
    fun α d => (∀ i ∈ S, (A *ᵥ d) i = 0) ∧ ∃ (y : SingularSimplex M 2 → ℝ)
      (b : SingularSimplex M 1 → ℝ), y ∈ relativeTwoCocycles (∅ : Set M) ∧
        α.1 = y + coboundaryOne b ∧ h.HasBoxForm y d
  have hex : ∀ α, ∃ d, (∀ i, (A *ᵥ d) (e i) = 0) ∧ Rel α d := fun α => by
    have hα : α.1 ∈ relativeTwoCocycles (∅ : Set M) := hb ▸ α.2
    obtain ⟨O, hO, hΓO, b, hb'⟩ := hΓ.exists_nhds_eq_coboundaryOne hα
    have hy : α.1 - coboundaryOne b ∈ relativeTwoCocycles (∅ : Set M) := sub_mem hα
      (coboundaryOne_mem_relativeTwoCocycles fun s hs =>
        absurd (hs ⟨simplexVertex 0, rfl⟩) (notMem_empty _))
    obtain ⟨ε, r, R, hε, hr, hR, ha, hsub⟩ := h.exists_subset_keptSet hO.isClosed_compl.isCompact
      (by rw [hcov]; exact compl_subset_compl.2 hΓO)
    obtain ⟨d, hd, hform⟩ := h.exists_boxForm h0 hε hr hR ha hy fun s hs => by
      rw [Pi.sub_apply, hb' s (hs.trans (compl_subset_comm.1 hsub)), sub_self]
    exact ⟨d, fun i => hd _ (hmemS i), hd, _, b, hy, (sub_add_cancel _ _).symm, hform⟩
  have hex' : ∀ d, (∀ i, (A *ᵥ d) (e i) = 0) → ∃ α, Rel α d := fun d hd => by
    have hd' : ∀ i ∈ S, (A *ᵥ d) i = 0 := fun i hi => by
      obtain ⟨m, rfl⟩ : i ∈ range e := (S.range_orderEmbOfFin rfl).symm ▸ hi
      exact hd m
    obtain ⟨y, hy, hform⟩ := h.exists_cocycle_boxForm h0 hd'
    exact ⟨⟨y, hb.symm ▸ hy⟩, hd', y, 0, hy, by funext s; simp [coboundaryOne], hform⟩
  have hval : ∀ α β d d', Rel α d → Rel β d' →
      relativeCupForm ((𝓡 4).boundary M) c α β = d ⬝ᵥ A *ᵥ d' := by
    rintro α β d d' ⟨-, y, b, hy, hαy, hform⟩ ⟨hd', y', b', hy', hβy, hform'⟩
    have hc0 : singularBoundary M 3 c ∈ chainsWithin (∅ : Set M) 3 := hb ▸ hc.1
    have hcb : coboundaryOne b' ∈ relativeTwoCocycles (∅ : Set M) :=
      coboundaryOne_mem_relativeTwoCocycles fun s hs =>
        absurd (hs ⟨simplexVertex 0, rfl⟩) (notMem_empty _)
    show cupEvaluation c α.1 β.1 = _
    have hz := fun (u : SingularSimplex M 1 → ℝ) (a : SingularSimplex M 2 → ℝ)
      (ha : a ∈ relativeTwoCocycles (∅ : Set M)) => cupEvaluation_eq_zero_of_coboundary
        (β := u) (a := coboundaryOne u) (fun s => coboundaryOne_eq_evalChain u s) ha hc0
    rw [hαy, hβy]
    simp only [map_add, LinearMap.add_apply]
    rw [(hz b' y hy).2, (hz b y' hy').1, (hz b _ hcb).1, add_zero, add_zero, add_zero]
    exact h.cupEvaluation_eq_dotProduct hc hy hy' hform hform' hd'
  have := hasSignature_sub_of_values hext hc Rel hex hex' hval
  rwa [hF0, sub_zero] at this

/-- The only signature of a closed four-manifold with a Kirby diagram is that of the linking
matrix. -/
theorem SpatialFramedLink.IsKirbyDiagram.hasSignature_iff [T2Space M] [CompactSpace M]
    (hK : F.IsKirbyDiagram S o) (k : ℤ) : HasSignature o k ↔ k = signature F.linkingMatrix :=
  ⟨fun hk => hk.unique hK.hasSignature, fun hk => hk ▸ hK.hasSignature⟩

end Canon

end
