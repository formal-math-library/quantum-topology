import Canon.Bridge.Proofs.Kirby.Dotted.Boundary
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Presentation
import Canon.Bridge.Proofs.Kirby.Dotted.Signature
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.Birth
import Canon.Lemmas.Kirby.DottedConnected
import Canon.Lemmas.Links.Proofs.TensorCat.Conformed
import Canon.Lemmas.Links3.Proofs.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.Links3.Proofs.Manifold.BordismMorse
import Canon.Lemmas.Links3.Proofs.Manifold.MorseIndex
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BrodaInvariant
import Canon.QuantumInvariant.Broda.Proofs.Assembly
import Canon.QuantumInvariant.Dichromatic.Proofs.IdentityFunctor.KirbyNumber
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Premodular

/-!
# Broda's invariant of a closed oriented 4-manifold

`Canon.IsBrodaValue` and `Broda.IsInvariant` read Broda's number off two sorts of pictures of a
handlebody: links in space with a Morse function that orders the handles, and links in the 3-sphere
along which the handles are attached.  One link has the same number in both.  When the two Gauss
sums `p⁺` and `p⁻` of the category are not zero, every picture of a manifold of signature `σ` has
the number `(p⁺ / r) ^ σ`, so the two notions agree.  Categories with a vanishing Gauss sum are left
out: there the number can change from one picture to another.

## Main results

* `value_eq_brodaFormula`: the two versions of Broda's number of a link, in every ribbon fusion
  category.
* `isBrodaValue_iff_isInvariant`: the two notions agree in a 3-conformed category.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Filter
open scoped Manifold ContDiff Topology

namespace Published3.Links.BrodaValue

section Connected

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {f : M → ℝ} {p : M} {i : ℕ}

/-- At a local minimum the Morse index is zero. -/
theorem eq_zero_of_isLocalMin (h : Canon.HasMorseIndex n f p i) (hm : IsLocalMin f p) : i = 0 := by
  obtain ⟨hi, χ, -, hp, hp0, hχ⟩ := h
  by_contra h0
  let l : Fin n := ⟨0, by omega⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => t • EuclideanSpace.single l 1
  have hγ : Tendsto γ (𝓝 0) (𝓝 (χ p)) := by
    rw [hp0, ← zero_smul ℝ (EuclideanSpace.single l (1 : ℝ))]
    exact (by fun_prop : Continuous γ).continuousAt
  have ht := hγ.eventually (χ.open_target.mem_nhds (χ.map_source hp))
  have hl := (χ.left_inv hp ▸ (χ.continuousAt_symm (χ.map_source hp)).tendsto.comp hγ).eventually hm
  obtain ⟨t, ⟨ht, hl⟩, ht0⟩ :=
    (((ht.and hl).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ≠ 0)).exists
  have h := hχ _ (χ.map_target ht)
  rw [χ.right_inv ht, Finset.sum_eq_single l (fun j _ hj => by simp [γ, hj])
    fun h => absurd (Finset.mem_univ l) h] at h
  have : f p ≤ f (χ.symm (γ t)) := hl
  have hs : Canon.morseSign i l = -1 := if_pos (Nat.pos_of_ne_zero h0)
  rw [h, hs] at this
  simp [γ] at this
  nlinarith [sq_pos_of_ne_zero ht0]

/-- A compact manifold with a Morse function that has one point of index zero is connected. -/
theorem connectedSpace_of_existsUnique_hasMorseIndex [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
    (hf : Canon.IsMorseFunction (𝓡 n) f) (h : ∃! x, Canon.HasMorseIndex n f x 0) :
    ConnectedSpace M := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨p, -, hp⟩ := h
  refine connectedSpace_iff_connectedComponent.2 ⟨p, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨q, hq, hmin⟩ := isClosed_connectedComponent.isCompact.exists_isMinOn
    ⟨x, mem_connectedComponent⟩ hf.1.continuous.continuousOn
  have hloc : IsLocalMin f q := hmin.isLocalMin (isOpen_connectedComponent.mem_nhds hq)
  have hc := hf.2 q (HandleCalculus.isCriticalPoint_of_isLocalExtr hf.1 (.inl hloc))
  obtain ⟨i, hi⟩ := MorseIndex.exists_hasMorseIndex (.of_forall fun x => hf.1 x)
    ((BordismMorse.isNondegenerateCriticalPoint_iff hc.2.1).1 hc)
  obtain rfl := eq_zero_of_isLocalMin hi hloc
  rw [← hp q hi, ← connectedComponent_eq hq]
  exact mem_connectedComponent

end Connected

section Category

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFusionCategory k C]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Finite (Canon.SimpleClass C)]

/-- In a 3-conformed category the value of the Hopf link coloured by the weighted sum of the simple
objects is the product of the two Gauss sums, and the dimension is not zero. -/
theorem kirbyHopfValue_eq_gaussSum_mul (h3 : Canon.IsThreeConformed k C) :
    Canon.kirbyHopfValue k C = Canon.gaussSum k C * Canon.gaussSumInv k C ∧
      Canon.sphericalDim k C ≠ 0 := by
  classical
  let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have := Canon.simple_unit k (C := C)
  have hθ : ∀ s : Canon.SimpleClass C, Canon.muegerCentre C s.rep →
      Canon.twistScalar k s.rep = 1 := by
    intro s hs
    have h := Canon.sum_twist_mul_qdim_mul_sMatrix (k := k) (C := C) s
    have e : ∑ X : Canon.SimpleClass C, Canon.twistScalar k X.rep * Canon.qdim k X.rep *
        Canon.sMatrix k C X s = Canon.qdim k s.rep * Canon.gaussSum k C := by
      rw [Canon.gaussSum, Finset.mul_sum]
      refine Finset.sum_congr (by ext; simp) fun X _ => ?_
      rw [Canon.sMatrix_comm, Canon.sMatrix_apply_of_muegerCentre k s X hs]
      ring
    have e' := h.symm.trans (congrArg (· * Canon.twistScalar k s.rep)
      ((Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans e))
    exact (mul_eq_left₀ (mul_ne_zero (Canon.qdim_ne_zero (k := k) s.rep (id_nonzero _)) h3.1)).1
      e'.symm
  have hprod := HandleCalculus.gaussSum_mul_gaussSumInv_of_transparent k hθ
  refine ⟨?_, left_ne_zero_of_mul (hprod ▸ mul_ne_zero h3.1 h3.2)⟩
  rw [hprod, Canon.kirbyHopfValue, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr (by ext; simp) fun s _ => ?_
  have h := HandleCalculus.sum_qdim_mul_sMatrix_eq k s
  calc _ = Canon.qdim k s.rep * ∑ t : Canon.SimpleClass C, Canon.qdim k t.rep *
        Canon.sMatrix k C s t := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr (by ext; simp) fun t _ => by ring
    _ = _ := by
        rw [h]
        split_ifs <;> ring

variable {k C} {r : k} {F U : Canon.SpatialFramedLink} {N : Canon.ClosedOrientedManifold 3}

/-- In a 3-conformed category Broda's number of a framed link on which surgery gives what surgery
on a zero-framed unlink gives is the power of `p⁺ / r` by the signature of its linking matrix. -/
theorem brodaFormula_eq_zpow (h3 : Canon.IsThreeConformed k C)
    (hr : r ^ 2 = Canon.kirbyHopfValue k C)
    (hU : U.toLink = Canon.Link.unlink U.numComponents) (hU0 : ∀ i, U.framingNumber i = 0)
    (hFN : F.IsSurgeryPresentation N.orientation) (hUN : U.IsSurgeryPresentation N.orientation)
    {m : ℕ} {d : Canon.SlicedTangle (Fin m) (Canon.SlicedTangle.NoCoupon (Fin m)) [] []}
    (hd : d.IsComponentLabelled) (hrep : d.linkDiagram.RepresentsFramed F) :
    Canon.brodaFormula k C r F d hd =
      (Canon.gaussSum k C / r) ^ ((F.sigmaPos : ℤ) - F.sigmaNeg) := by
  obtain ⟨hb, hN⟩ := kirbyHopfValue_eq_gaussSum_mul k C h3
  have hr' := hr.trans hb
  have hr0 : r ≠ 0 := fun h0 => mul_ne_zero h3.1 h3.2 (by rw [← hr', h0, zero_pow two_ne_zero])
  have hM : U.linkingMatrix = 0 :=
    Canon.SpatialFramedLink.linkingMatrix_eq_zero_of_numCrossings_eq_zero
      (Canon.SpatialFramedLink.representsFramed_circles_of_toLink_eq_unlink hU hU0) rfl
  have hnull : (F.linkingNullity : ℤ) = U.numComponents := by
    have h1 := Canon.ClosedOrientedManifold.IsPresentedBy.nullity_eq (M := N)
      ⟨N, hFN, Canon.AreOrientedHomeomorphic.refl _⟩ ⟨N, hUN, Canon.AreOrientedHomeomorphic.refl _⟩
    have h2 := Canon.SpatialFramedLink.linkingNullity_eq U
    have h3 : U.linkingNullity = U.numComponents := by
      simp [Canon.SpatialFramedLink.linkingNullity, hM]
    rw [Canon.SpatialFramedLink.linkingNullity_eq]
    simp only [Canon.SpatialFramedLink.sigmaPos, Canon.SpatialFramedLink.sigmaNeg] at h2 ⊢
    omega
  have he : r / Canon.gaussSumInv k C = Canon.gaussSum k C / r := by
    rw [div_eq_div_iff h3.2 hr0, ← hr', sq]
  rw [Canon.brodaFormula, hnull, Dichromatic.IdentityFunctor.colouringSum_eq_of_unlink_surgery hr'
    h3.1 h3.2 hU hU0 hFN hUN hd hrep, he, ← neg_sub (m : ℤ), zpow_neg, zpow_neg, zpow_natCast]
  have := zpow_ne_zero ((m : ℤ) - U.numComponents) hr0
  field_simp

open TensorCat in
omit [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] in
/-- The value of a braid word is Broda's number of every framed closure of its braid. -/
theorem value_eq_brodaFormula [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (r : k) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hF : Canon.BraidGroup.IsFramedClosure (Canon.BraidGroup.ofWord w) F)
    {d : Canon.SlicedTangle (Fin F.numComponents)
      (Canon.SlicedTangle.NoCoupon (Fin F.numComponents)) [] []}
    (hd : d.IsComponentLabelled) (hrep : d.linkDiagram.RepresentsFramed F) :
    Broda.IsInvariant.value k (otherTwist C) (fun a : SimpleClass C => a.out) r w =
      Canon.brodaFormula k C r F d hd := by
  have hdim := otherSphericalDim_eq k (isRibbon_otherTwist C)
    ⟨IsFusion.of_otherFusionCategory k C, isRibbon_otherTwist C⟩
  rw [toOtherRibbonCategory_otherTwist] at hdim
  rw [Broda.IsInvariant.value, Canon.brodaFormula, Braid.nullity_eq_linkingNullity hF,
    ReshetikhinTuraev.card_component_eq_numComponents w hF,
    ReshetikhinTuraev.kirbySum_eq_colouringSum k (otherTwist C) (fun _ => rfl)
      (fun a : SimpleClass C => a.out) otherSimpleClassEquiv.symm (fun _ => ⟨Iso.refl _⟩) w hF d hd
      hrep, hdim]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- In a 3-conformed category the only Broda value of a closed connected oriented 4-manifold of
signature `s` is `(p⁺ / r) ^ s`. -/
theorem isBrodaValue_iff_eq_zpow [ConnectedSpace M] (h3 : Canon.IsThreeConformed k C)
    (hr : r ^ 2 = Canon.kirbyHopfValue k C) {o : Canon.ManifoldOrientation (𝓡 4) M} {s : ℤ}
    (hs : Canon.HasSignature o s) (x : k) :
    Canon.IsBrodaValue k C r o x ↔ x = (Canon.gaussSum k C / r) ^ s := by
  have key : ∀ {L : Canon.SpatialFramedLink} {S : Finset (Fin L.numComponents)} {m : ℕ}
      {d : Canon.SlicedTangle (Fin m) (Canon.SlicedTangle.NoCoupon (Fin m)) [] []}
      (hd : d.IsComponentLabelled), L.IsKirbyDiagram S o → d.linkDiagram.RepresentsFramed L →
        Canon.brodaFormula k C r L d hd = (Canon.gaussSum k C / r) ^ s := by
    intro L S m d hd hL hrep
    obtain ⟨U, N, hU, hU0, hLN, hUN⟩ := hL.2.1
    rw [(hL.hasSignature_iff s).1 hs, brodaFormula_eq_zpow h3 hr hU hU0 hLN hUN hd hrep]
    rfl
  constructor
  · rintro ⟨-, -, L, S, m, d, hd, hL, hrep, rfl⟩
    exact key hd hL hrep
  · rintro rfl
    obtain ⟨L, S, hL⟩ := Canon.exists_isKirbyDiagram o
    obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
    obtain ⟨hb, hN⟩ := kirbyHopfValue_eq_gaussSum_mul k C h3
    exact ⟨hr, ⟨hb ▸ mul_ne_zero h3.1 h3.2, hN⟩, L, S, _, d, hd.isComponentLabelled, hL,
      hd.representsFramed, (key hd.isComponentLabelled hL hd.representsFramed).symm⟩

open TensorCat in
/-- In a 3-conformed category the generalized Broda invariant of a closed connected oriented
4-manifold of signature `s` is `(p⁺ / r) ^ s`. -/
theorem isInvariant_iff_eq_zpow [ConnectedSpace M] (h3 : Canon.IsThreeConformed k C)
    (hr : r ^ 2 = Canon.kirbyHopfValue k C) {o : Manifold.Orientation (𝓡 4) M} {s : ℤ}
    (hs : Manifold.IsSignature 1 o s) (x : k) :
    Broda.IsInvariant k (otherTwist C) r M o x ↔ x = (Canon.gaussSum k C / r) ^ s := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M
  have hC : IsPremodular k (otherTwist C) :=
    ⟨IsFusion.of_otherFusionCategory k C, isRibbon_otherTwist C⟩
  have key : ∀ {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
      {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      {e : Fin m → ReshetikhinTuraev.Component w} {d : Set (Fin m)}
      (_ : Fintype (SimpleClass C)) (_ : HasBiproduct fun a : SimpleClass C => a.out),
      Braid.IsFramedClosure w L e → Kirby.IsDottedPresentation L d M o →
        Broda.IsInvariant.value k (otherTwist C) (fun a : SimpleClass C => a.out) r w =
          (Canon.gaussSum k C / r) ^ s := by
    intro n m w L e d _ _ he hP
    obtain ⟨U, N, hU, hU0, hUN, hLN, -⟩ := hP.exists_unlink_surgery
    obtain ⟨F, hF, hFN⟩ := Broda.exists_isFramedClosure_isSurgeryPresentation he hLN
    obtain ⟨d, hd⟩ := F.exists_isNumberedDiagram
    have hdim4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    rw [value_eq_brodaFormula r hF hd.isComponentLabelled hd.representsFramed,
      brodaFormula_eq_zpow h3 hr hU hU0 hFN hUN hd.isComponentLabelled hd.representsFramed,
      (Manifold.existsUnique_isSignature (k := 1) hdim4 o).unique hs hP.isSignature,
      ← Braid.signature_eq_sigmaPos_sub_sigmaNeg hF,
      ReshetikhinTuraev.braidClosureValue.signature, Matrix.signature, he.posInertia_linkingMatrix,
      he.negInertia_linkingMatrix]
  constructor
  · rintro ⟨-, -, -, n, w, m, L, e, d, he, hP, h₁, h₂, rfl⟩
    exact key h₁ h₂ he hP
  · rintro rfl
    obtain ⟨m, L, d, hP⟩ := Kirby.exists_isDottedPresentation o
    obtain ⟨n, w, e, he⟩ := L.exists_isFramedClosure
    obtain ⟨hb, hN⟩ := kirbyHopfValue_eq_gaussSum_mul k C h3
    have hopf := otherKirbyHopfValue_eq k (isRibbon_otherTwist C) hC
    rw [toOtherRibbonCategory_otherTwist] at hopf
    have hS : ∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep := inferInstance
    have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    let _ : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
    let _ : Fintype (SimpleClass C) := Fintype.ofEquiv _ otherSimpleClassEquiv
    exact ⟨(Published.Links.Conformed.isFourConformed_iff k C).2
        ⟨hS, hb ▸ mul_ne_zero h3.1 h3.2, hN⟩, hr.trans hopf,
      (Published.Links.Conformed.forall_hasScalarEnd_iff k C).1 hS, n, w,
      m, L, e, d, he, hP, inferInstance, inferInstance, (key _ _ he hP).symm⟩

/-- **Agreement.**  In a 3-conformed category the two notions of Broda's invariant of a closed
oriented 4-manifold agree. -/
theorem isBrodaValue_iff_isInvariant (h3 : Canon.IsThreeConformed k C)
    (o : Canon.ManifoldOrientation (𝓡 4) M) (x : k) :
    Canon.IsBrodaValue k C r o x ↔
      Broda.IsInvariant k (TensorCat.otherTwist C) r M (Manifold.Orientation.ofOther o) x := by
  have hC : TensorCat.IsPremodular k (TensorCat.otherTwist C) :=
    ⟨TensorCat.IsFusion.of_otherFusionCategory k C, TensorCat.isRibbon_otherTwist C⟩
  have hopf := TensorCat.otherKirbyHopfValue_eq k (TensorCat.isRibbon_otherTwist C) hC
  rw [TensorCat.toOtherRibbonCategory_otherTwist] at hopf
  have h : ConnectedSpace M → r ^ 2 = Canon.kirbyHopfValue k C → (Canon.IsBrodaValue k C r o x ↔
      Broda.IsInvariant k (TensorCat.otherTwist C) r M (Manifold.Orientation.ofOther o) x) := by
    intro _ hr
    have hdim4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    have : Module.Finite ℝ (AlgebraicTopology.relativeCohomology ℝ M ℝ ((𝓡 4).boundary M) 2) := by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
      exact AlgebraicTopology.finiteDimensional_relativeCohomology_empty_of_compactSpace (𝓡 4) M 1
    obtain ⟨L, S, hL⟩ := Canon.exists_isKirbyDiagram o
    have hs := (hL.hasSignature_iff _).2 rfl
    rw [isBrodaValue_iff_eq_zpow h3 hr hs, isInvariant_iff_eq_zpow h3 hr
      ((RelativeCohomology.hasSignature_iff hdim4 o _).1 hs)]
  constructor
  · intro hx
    obtain ⟨hr, -, L, S, m, d, hd, ⟨-, -, τ, Δ, ψ, σ, Γ, -, -, -, f, b, hf⟩, -⟩ := id hx
    exact (h (connectedSpace_of_existsUnique_hasMorseIndex hf.1 hf.2.2.2.1) hr).1 hx
  · intro hx
    obtain ⟨-, hr, -, n, w, m, L, e, d, -, hP, -⟩ := id hx
    exact (h hP.connectedSpace (hr.trans hopf.symm)).2 hx

end Category

end Published3.Links.BrodaValue
