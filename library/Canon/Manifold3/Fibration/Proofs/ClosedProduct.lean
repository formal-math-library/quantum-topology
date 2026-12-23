/-
A manifold between two closed surfaces that carry its group is a product.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Manifold3.Fibration.Proofs.AnnulusThroughCurve
import Canon.Manifold3.Fibration.Proofs.BandModel
import Canon.Manifold3.Fibration.Proofs.CircleMap
import Canon.Manifold3.Fibration.Proofs.ClosedSurfaceFacts
import Canon.Manifold3.Fibration.Proofs.CutEnd
import Canon.Manifold3.Fibration.Proofs.Product
import Canon.Manifold3.Fibration.Proofs.RegularBand
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport

/-!
# A manifold between two closed surfaces that carry its group is a product

An irreducible compact 3-manifold whose boundary is two copies of a closed surface, neither a
sphere nor with group of order two, each carrying the fundamental group, is the product of the
lower one with the interval, orientable or not.

Route: an annulus through a circle that does not separate the lower surface is the fibre over `1`
of a map to the circle; the band a collar of it leaves has two bordered surfaces as ends, so is a
product, and the collar closes this up to the product.

## Main results

* `Manifold3.exists_homeomorph_prod_of_boundaryless`
-/

noncomputable section

open Set Function Topology Metric Real
open scoped unitInterval Manifold ContDiff

namespace Manifold3

/-- Bijectivity on fundamental groups passes from an embedding to the inclusion of its range. -/
theorem bijective_map_val_range {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {i : C(P, X)} (hi : IsEmbedding i) (h : ∀ p, Bijective (FundamentalGroup.map i p))
    (x : ↥(range i)) :
    Bijective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range i), X))
      x) := by
  obtain ⟨p, rfl⟩ := hi.toHomeomorph.surjective x
  refine (Bijective.of_comp_iff _
    (FundamentalGroup.map_homeomorph_bijective hi.toHomeomorph p)).1 ?_
  rw [show (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range i), X))
      (hi.toHomeomorph p)) ∘ FundamentalGroup.map (hi.toHomeomorph : C(P, ↥(range i))) p =
    FundamentalGroup.map i p from funext fun g => (FundamentalGroup.map_comp_apply
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range i), X))
      (hi.toHomeomorph : C(P, ↥(range i))) p g).symm]
  exact h p

open CategoryTheory in
/-- Injectivity on fundamental groups passes to homotopic maps. -/
private theorem injective_map_of_homotopic {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f g : C(Y, Z)} (h : f.Homotopic g) {y : Y} (hg : Injective (FundamentalGroup.map g y)) :
    Injective (FundamentalGroup.map f y) := by
  obtain ⟨H⟩ := h
  intro p q hpq
  refine hg ?_
  let η := asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)
  have h1 : (FundamentalGroupoid.map g).map p = (FundamentalGroupoid.map g).map q := by
    rw [← NatIso.naturality_1 η, ← NatIso.naturality_1 η]
    exact congrArg (fun z => η.inv.app _ ≫ z ≫ η.hom.app _) hpq
  exact h1

/-- An annulus is no sphere. -/
private theorem isEmpty_circle_prod_homeomorph_sphere :
    IsEmpty (Circle × I ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => ?_⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (Circle × I) := e.toHomotopyEquiv.simplyConnectedSpace
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : Subsingleton (Multiplicative ℤ) :=
    (((Circle.fundamentalGroupEquiv 1).symm.trans
      (FundamentalGroup.fstMulEquiv (1 : Circle) (0 : I)).symm).toEquiv).subsingleton
  have h10 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective (Subsingleton.elim _ _)
  exact one_ne_zero h10

/-- An embedded product of an annulus with the line carries the coordinate along the annulus. -/
private theorem exists_alongAnnulus {X : Type} [TopologicalSpace X] {A : Set X}
    (eA : Circle × I ≃ₜ A) {e : A × ℝ → X} (he : IsEmbedding e) :
    ∃ G : C(↥(range e) × I, X), ∀ z t₀ r t, G (⟨e (eA (z, t₀), r), mem_range_self _⟩, t) =
      e (eA (z, t), r) := by
  refine ⟨⟨fun x => e (eA ((eA.symm (he.toHomeomorph.symm x.1).1).1, x.2),
    (he.toHomeomorph.symm x.1).2), ?_⟩, fun z t₀ r t => ?_⟩
  · have h := he.toHomeomorph.symm.continuous.comp (continuous_fst (X := ↥(range e)) (Y := I))
    exact he.continuous.comp ((eA.continuous.comp (((continuous_fst.comp (eA.symm.continuous.comp
      (continuous_fst.comp h)))).prodMk continuous_snd)).prodMk (continuous_snd.comp h))
  · show e (eA ((eA.symm (he.toHomeomorph.symm _).1).1, t), (he.toHomeomorph.symm _).2) = _
    rw [show he.toHomeomorph.symm ⟨e (eA (z, t₀), r), mem_range_self _⟩ = (eA (z, t₀), r) from
      he.toHomeomorph.symm_apply_eq.2 rfl, eA.symm_apply_apply]

/-- **A manifold between two closed surfaces with its fundamental group is a product.**  Its
boundary is two copies of a closed surface, neither a sphere nor with group of order two, and
both are bijective on fundamental groups.  The homeomorphism keeps the lower surface and carries
the upper end onto the upper surface. -/
theorem exists_homeomorph_prod_of_boundaryless {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] (hX : Manifold3.IsIrreducible X)
    {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P] [ConnectedSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]
    (hP : (𝓡∂ 2).boundary P = ∅) (hsph : IsEmpty (P ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hP2 : ∀ x : P, IsEmpty (FundamentalGroup P x ≃* Multiplicative (ZMod 2)))
    (i₀ i₁ : C(P, X)) (h₀ : IsEmbedding i₀) (h₁ : IsEmbedding i₁)
    (hd : Disjoint (range i₀) (range i₁)) (hbd : (𝓡∂ 3).boundary X = range i₀ ∪ range i₁)
    (hi₀ : ∀ p, Bijective (FundamentalGroup.map i₀ p))
    (hi₁ : ∀ p, Bijective (FundamentalGroup.map i₁ p)) :
    ∃ H : P × I ≃ₜ X, (∀ p, H (p, 0) = i₀ p) ∧ range (fun p => H (p, 1)) = range i₁ := by
  classical
  have : LocallyPathConnectedSpace X := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : LocallyPathConnectedSpace P := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2)
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have hC₀ : range i₀ ⊆ (𝓡∂ 3).boundary X := hbd.symm ▸ subset_union_left
  have hC₁ : range i₁ ⊆ (𝓡∂ 3).boundary X := hbd.symm ▸ subset_union_right
  have hcl₀ : IsClosed (range i₀) := (isCompact_range i₀.continuous).isClosed
  have hcl₁ : IsClosed (range i₁) := (isCompact_range i₁.continuous).isClosed
  have hrest₀ : IsClosed ((𝓡∂ 3).boundary X \ range i₀) := by
    rw [hbd, union_sdiff_left, hd.symm.sdiff_eq_left]
    exact hcl₁
  have hrest₁ : IsClosed ((𝓡∂ 3).boundary X \ range i₁) := by
    rw [hbd, union_sdiff_right, hd.sdiff_eq_left]
    exact hcl₀
  -- the annulus through a circle that does not separate the lower surface
  set θ₀ := h₀.toHomeomorph
  have : PathConnectedSpace ↥(range i₀) := θ₀.surjective.pathConnectedSpace θ₀.continuous
  obtain ⟨p₀⟩ := (inferInstance : Nonempty P)
  obtain ⟨χ, hχ⟩ := exists_hom_of_closed_surface hP hsph hP2 p₀
  let ψ := MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective θ₀ p₀)
  obtain ⟨A, eA, hA, hAinj, hAbd, hA₀, hAsep⟩ := exists_annulus_of_boundary_surface hX
    (C₀ := range i₀) (by rwa [Canon.manifoldBoundary_eq_boundary]) hcl₀
    (by rwa [Canon.manifoldBoundary_eq_boundary]) (fun x => by
      obtain ⟨c, hc⟩ := hasPlaneCharts_of_boundary_eq_empty hP (θ₀.symm x)
      exact ⟨θ₀.symm.toOpenPartialHomeomorph.trans c, by simp [hc]⟩)
    (bijective_map_val_range h₀ hi₀) (θ₀ p₀) (χ := χ.comp ψ.symm.toMonoidHom) (fun h => hχ (by
      refine MonoidHom.ext fun g => ?_
      have := DFunLike.congr_fun h (ψ g)
      rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ψ.symm_apply_apply] at this))
  have hc₀ : ∀ p, (eA p : X) ∈ range i₀ ↔ p.2 = 0 := fun p =>
    (hA₀ p).trans ⟨fun h => Subtype.ext h, fun h => by rw [h]; rfl⟩
  have hc₁ : ∀ p, (eA p : X) ∈ range i₁ ↔ p.2 = 1 := fun p => by
    constructor
    · intro h
      rcases (hAbd p).1 (by rw [Canon.manifoldBoundary_eq_boundary]; exact hC₁ h) with h0 | h1
      · exact absurd h (fun h => disjoint_left.1 hd ((hA₀ p).2 h0) h)
      · exact Subtype.ext h1
    · intro h
      have hb : (eA p : X) ∈ (𝓡∂ 3).boundary X := by
        rw [← Canon.manifoldBoundary_eq_boundary]
        exact (hAbd p).2 (.inr (by rw [h]; rfl))
      refine (hbd.subset hb).resolve_left fun h0 => ?_
      rw [hc₀, h] at h0
      exact one_ne_zero h0
  -- it is a regular fibre, and its collar leaves a band
  obtain ⟨F, hF, hFA, hreg1, -⟩ := exists_collapse hA
  obtain ⟨a, e, ha, ha4, hreg, he, he0, hebd, heW, hlev₁, hlev₂⟩ :=
    Circle.exists_regularBand hF hFA hreg1
  have hab : a < 1 - a := by linarith
  have hb : 1 - a < a + 1 := by linarith
  set W := F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a (1 - a))
  have hWc : IsClosed W :=
    ((isCompact_Icc.image (by fun_prop)).isClosed).preimage F.continuous
  have hWpc : IsPathConnected W := by
    refine isPathConnected_cut he0 hebd hC₀ hrest₀ he heW eA hAinj h₀ hi₀ hc₀ ?_
    rw [show (i₀ ⁻¹' A)ᶜ = θ₀ ⁻¹' (Subtype.val ⁻¹' Aᶜ) from rfl,
      θ₀.isPreconnected_preimage]
    exact hAsep
  obtain ⟨hE₀, hπ₀⟩ :=
    isPathConnected_cutEnd_and_bijective he0 hebd hC₀ hrest₀ he heW eA hAinj h₀ hi₀ hc₀ hWpc
  obtain ⟨hE₁, hπ₁⟩ :=
    isPathConnected_cutEnd_and_bijective he0 hebd hC₁ hrest₁ he heW eA hAinj h₁ hi₁ hc₁ hWpc
  -- the ends of the arc are the unit levels of the collar
  have hlev : ∀ x, (F x = Circle.exp (2 * π * a) ∨ F x = Circle.exp (2 * π * (1 - a))) ↔
      ∃ z t r, |r| = (1 : ℝ) ∧ e (eA (z, t), r) = x := by
    intro x
    rw [hlev₁, hlev₂]
    constructor
    · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
      all_goals obtain ⟨⟨z, t⟩, rfl⟩ := eA.surjective s
      · exact ⟨z, t, 1, abs_one, rfl⟩
      · exact ⟨z, t, -1, by simp, rfl⟩
    · rintro ⟨z, t, r, hr, rfl⟩
      rcases (abs_eq zero_le_one).1 hr with rfl | rfl
      exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  have hlevW : ∀ {x}, (F x = Circle.exp (2 * π * a) ∨ F x = Circle.exp (2 * π * (1 - a))) →
      x ∈ W := by
    rintro x (h | h)
    exacts [⟨a, ⟨le_rfl, hab.le⟩, h.symm⟩, ⟨1 - a, ⟨hab.le, le_rfl⟩, h.symm⟩]
  have hnotW : ∀ {s r}, |r| < (1 : ℝ) → e (s, r) ∉ W := fun {s r} hr h =>
    heW.superset h ⟨(s, r), hr, rfl⟩
  have hcompl : ∀ {x}, x ∉ W → ∃ z t r, |r| < (1 : ℝ) ∧ e (eA (z, t), r) = x := fun {x} hx => by
    obtain ⟨⟨s, r⟩, hr, rfl⟩ := not_not.1 fun h => hx (heW.subset h)
    obtain ⟨⟨z, t⟩, rfl⟩ := eA.surjective s
    exact ⟨z, t, r, hr, rfl⟩
  have hmem₀ : ∀ z t r, e (eA (z, t), r) ∈ range i₀ ↔ t = 0 := fun z t r =>
    (mem_range_collar_iff he0 hebd hC₀ hcl₀ hrest₀ he.continuous _ _).trans (hc₀ _)
  have hmem₁ : ∀ z t r, e (eA (z, t), r) ∈ range i₁ ↔ t = 1 := fun z t r =>
    (mem_range_collar_iff he0 hebd hC₁ hcl₁ hrest₁ he.continuous _ _).trans (hc₁ _)
  -- the fibres over the ends of the arc are copies of the annulus
  have hfib : ∀ c, c = a ∨ c = 1 - a → ∃ r : ℝ, ∀ x,
      F x = Circle.exp (2 * π * c) ↔ ∃ s, e (s, r) = x := by
    rintro c (rfl | rfl)
    exacts [⟨1, hlev₁⟩, ⟨-1, hlev₂⟩]
  have : CompactSpace ↥A := eA.compactSpace
  have : PathConnectedSpace Circle :=
    Surjective.pathConnectedSpace (f := Circle.exp) (fun z => ⟨_, Circle.exp_arg z⟩)
      Circle.exp.continuous
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hfibres : ∀ c, c = a ∨ c = 1 - a →
      IsPreconnected (F ⁻¹' {Circle.exp (2 * π * c)}) ∧
      (∀ x : ↥(F ⁻¹' {Circle.exp (2 * π * c)}),
        Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(F ⁻¹' {Circle.exp (2 * π * c)}), X)) x)) ∧
      IsEmpty (↥(F ⁻¹' {Circle.exp (2 * π * c)}) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    intro c hc
    obtain ⟨r, hr⟩ := hfib c hc
    let φ : C(↥A, ↥(F ⁻¹' {Circle.exp (2 * π * c)})) :=
      ⟨fun s => ⟨e (s, r), (hr _).2 ⟨s, rfl⟩⟩, (he.continuous.comp (by fun_prop)).subtype_mk _⟩
    have hφ : Bijective φ := ⟨fun s s' h =>
      (Prod.ext_iff.1 (he.injective (congrArg Subtype.val h))).1,
      fun x => ((hr _).1 x.2).imp fun s hs => Subtype.ext hs⟩
    let φH : ↥A ≃ₜ ↥(F ⁻¹' {Circle.exp (2 * π * c)}) :=
      φ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ)
    refine ⟨?_, fun x => ?_,
      ⟨fun h => isEmpty_circle_prod_homeomorph_sphere.false ((eA.trans φH).trans h)⟩⟩
    · have : PathConnectedSpace ↥A := eA.surjective.pathConnectedSpace eA.continuous
      have : ConnectedSpace ↥(F ⁻¹' {Circle.exp (2 * π * c)}) :=
        φH.surjective.connectedSpace φH.continuous
      exact (isConnected_iff_connectedSpace.2 this).isPreconnected
    obtain ⟨s, rfl⟩ := φH.surjective x
    let ι : C(↥(F ⁻¹' {Circle.exp (2 * π * c)}), X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hhom : (ι.comp φ).Homotopic ⟨Subtype.val, continuous_subtype_val⟩ :=
      ⟨{ toFun := fun q => e (q.2, (1 - (q.1 : ℝ)) * r)
         continuous_toFun := he.continuous.comp (by fun_prop)
         map_zero_left := fun s => by simp [ι, φ]
         map_one_left := fun s => by simpa using he0 s }⟩
    have hinj := injective_map_of_homotopic hhom (hAinj s)
    intro g g' hgg'
    obtain ⟨k, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective φH s).2 g
    obtain ⟨k', rfl⟩ := (FundamentalGroup.map_homeomorph_bijective φH s).2 g'
    exact congrArg _ (hinj ((FundamentalGroup.map_comp_apply ι φ s k).trans
      (hgg'.trans (FundamentalGroup.map_comp_apply ι φ s k').symm)))
  -- smooth models of the band and of its two ends
  have hirr := Circle.isIrreducible_band hF hab hb hreg hX hWpc.isConnected
    (fun c hc => (hfibres c hc).1) (fun c hc => (hfibres c hc).2.1) fun c hc => (hfibres c hc).2.2
  have hW3 := Circle.isTopologicalManifoldWithBoundary_band hF hab hb hreg
  have hirr' := hirr.toOther (.ofOther hW3)
  have : CompactSpace ↥W := isCompact_iff_compactSpace.1 hWc.isCompact
  have : ConnectedSpace ↥W := isConnected_iff_connectedSpace.1 hWpc.isConnected
  obtain ⟨Y, _, _, _, _, _, ⟨κ⟩⟩ := hW3.exists_halfSpaceModel
  have : ConnectedSpace Y := κ.surjective.connectedSpace κ.continuous
  obtain ⟨P', _, _, _, _, _, θ, hθ⟩ :=
    Circle.exists_smoothModel_boundaryBand hF ha ha4 hreg hC₀ hcl₀ hrest₀
  obtain ⟨Q', _, _, _, _, _, θ', hθ'⟩ :=
    Circle.exists_smoothModel_boundaryBand hF ha ha4 hreg hC₁ hcl₁ hrest₁
  have : ConnectedSpace ↥(range i₀ ∩ W) := isConnected_iff_connectedSpace.1 hE₀.isConnected
  have : ConnectedSpace ↥(range i₁ ∩ W) := isConnected_iff_connectedSpace.1 hE₁.isConnected
  have : ConnectedSpace P' := θ.symm.surjective.connectedSpace θ.symm.continuous
  have : ConnectedSpace Q' := θ'.symm.surjective.connectedSpace θ'.symm.continuous
  let j₀ : C(P', ↥W) := (ContinuousMap.inclusion (inter_subset_right : range i₀ ∩ W ⊆ W)).comp
    (θ : C(P', ↥(range i₀ ∩ W)))
  let j₁ : C(Q', ↥W) := (ContinuousMap.inclusion (inter_subset_right : range i₁ ∩ W ⊆ W)).comp
    (θ' : C(Q', ↥(range i₁ ∩ W)))
  let b₀ : C(P', Y) := (κ : C(↥W, Y)).comp j₀
  let b₁ : C(Q', Y) := (κ : C(↥W, Y)).comp j₁
  -- the side over the boundary of the lower end
  obtain ⟨G, hG⟩ := exists_alongAnnulus eA he.isEmbedding
  have hrep : ∀ p : ↥((𝓡∂ 2).boundary P'),
      ∃ z r, |r| = (1 : ℝ) ∧ (θ p : X) = e (eA (z, 0), r) := fun p => by
    obtain ⟨z, t, r, hr, hz⟩ := (hlev _).1 ((hθ p).1 p.2)
    obtain rfl := (hmem₀ z t r).1 (hz ▸ (θ p).2.1)
    exact ⟨z, r, hr, hz.symm⟩
  have hθe : ∀ p : ↥((𝓡∂ 2).boundary P'), (θ p : X) ∈ range e := fun p => by
    obtain ⟨z, r, -, hz⟩ := hrep p
    exact ⟨_, hz.symm⟩
  let sd : C(↥((𝓡∂ 2).boundary P') × I, X) := G.comp
    ⟨fun q => (⟨θ q.1, hθe q.1⟩, q.2), ((continuous_subtype_val.comp (θ.continuous.comp
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _).prodMk continuous_snd⟩
  have hsd : ∀ p t z r, (θ (p : ↥((𝓡∂ 2).boundary P')).1 : X) = e (eA (z, 0), r) →
      sd (p, t) = e (eA (z, t), r) := fun p t z r hz => by
    show G (⟨(θ p : X), hθe p⟩, t) = _
    rw [show (⟨(θ p : X), hθe p⟩ : ↥(range e)) = ⟨e (eA (z, 0), r), mem_range_self _⟩ from
      Subtype.ext hz, hG]
  have hsdW : ∀ q, sd q ∈ W := fun ⟨p, t⟩ => by
    obtain ⟨z, r, hr, hz⟩ := hrep p
    rw [hsd p t z r hz]
    exact hlevW ((hlev _).2 ⟨z, t, r, hr, rfl⟩)
  let side : C(↥((𝓡∂ 2).boundary P') × I, Y) :=
    (κ : C(↥W, Y)).comp ⟨fun q => ⟨sd q, hsdW q⟩, sd.continuous.subtype_mk _⟩
  have hb₀ : ∀ y : ↥W, κ y ∈ range b₀ ↔ (y : X) ∈ range i₀ := fun y =>
    ⟨fun ⟨p, hp⟩ => κ.injective hp ▸ (θ p).2.1, fun h => ⟨θ.symm ⟨y, h, y.2⟩, congrArg κ
      (Subtype.ext (congrArg Subtype.val (θ.apply_symm_apply ⟨(y : X), h, y.2⟩) :))⟩⟩
  have hb₁ : ∀ y : ↥W, κ y ∈ range b₁ ↔ (y : X) ∈ range i₁ := fun y =>
    ⟨fun ⟨p, hp⟩ => κ.injective hp ▸ (θ' p).2.1, fun h => ⟨θ'.symm ⟨y, h, y.2⟩, congrArg κ
      (Subtype.ext (congrArg Subtype.val (θ'.apply_symm_apply ⟨(y : X), h, y.2⟩) :))⟩⟩
  -- every point over an end of the arc is on the side
  have hsur : ∀ z t r, |r| = (1 : ℝ) → ∃ p, (θ (p : ↥((𝓡∂ 2).boundary P')).1 : X) =
      e (eA (z, 0), r) ∧ sd (p, t) = e (eA (z, t), r) := fun z t r hr => by
    have hend := (hlev _).2 ⟨z, 0, r, hr, rfl⟩
    set x : ↥(range i₀ ∩ W) := ⟨e (eA (z, 0), r), (hmem₀ z 0 r).2 rfl, hlevW hend⟩
    have hx : (θ (θ.symm x) : X) = e (eA (z, 0), r) := congrArg Subtype.val (θ.apply_symm_apply x)
    refine ⟨⟨θ.symm x, (hθ _).2 (by rw [hx]; exact hend)⟩, hx, ?_⟩
    exact hsd _ _ z r hx
  have hnonempty : ((𝓡∂ 2).boundary P').Nonempty := by
    obtain ⟨p, -⟩ := hsur 1 0 1 abs_one
    exact ⟨p, p.2⟩
  have hside₁ : range (fun p => side (p, 1)) = b₁ '' (𝓡∂ 2).boundary Q' := by
    refine Subset.antisymm (range_subset_iff.2 fun p => ?_) ?_
    · obtain ⟨z, r, hr, hz⟩ := hrep p
      have hval := hsd p 1 z r hz
      obtain ⟨q, hq⟩ := (hb₁ ⟨sd (p, 1), hsdW _⟩).2 (by
        show sd (p, 1) ∈ range i₁
        rw [hval, hmem₁])
      refine ⟨q, (hθ' q).2 ((hlev _).2 ⟨z, 1, r, hr, ?_⟩), hq⟩
      rw [← hval]
      exact (congrArg Subtype.val (κ.injective hq)).symm
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨z, t, r, hr, hz⟩ := (hlev _).1 ((hθ' q).1 hq)
      obtain rfl := (hmem₁ z t r).1 (hz ▸ (θ' q).2.1)
      obtain ⟨p, -, hp⟩ := hsur z 1 r hr
      exact ⟨p, congrArg κ (Subtype.ext (hp.trans hz))⟩
  have hboundary : (𝓡∂ 3).boundary Y = range b₀ ∪ range side ∪ range b₁ := by
    rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary κ]
    ext w
    obtain ⟨y, rfl⟩ := κ.surjective w
    rw [κ.injective.mem_set_image, Circle.mem_manifoldBoundary_band_iff hF hab hb hreg, mem_union,
      mem_union, hb₀, hb₁, ← or_assoc, Canon.manifoldBoundary_eq_boundary, hbd, mem_union]
    constructor
    · rintro (h | h | h)
      · obtain ⟨z, t, r, hr, hz⟩ := (hlev _).1 h
        obtain ⟨p, -, hp⟩ := hsur z t r hr
        exact .inl (.inr ⟨(p, t), congrArg κ (Subtype.ext (hp.trans hz))⟩)
      exacts [.inl (.inl h), .inr h]
    · rintro ((h | ⟨⟨p, t⟩, hp⟩) | h)
      · exact .inr (.inl h)
      · obtain ⟨z, r, hr, hz⟩ := hrep p
        refine .inl ((hlev _).2 ⟨z, t, r, hr, ?_⟩)
        rw [← hsd p t z r hz]
        exact congrArg Subtype.val (κ.injective hp)
      · exact .inr (.inr h)
  have hκ : ∀ y, Bijective (FundamentalGroup.map (κ : C(↥W, Y)) y) :=
    FundamentalGroup.map_homeomorph_bijective κ
  have hinj_side : Injective side := by
    rintro ⟨p, t⟩ ⟨p', t'⟩ h
    obtain ⟨z, r, -, hz⟩ := hrep p
    obtain ⟨z', r', -, hz'⟩ := hrep p'
    have h' : sd (p, t) = sd (p', t') := congrArg Subtype.val (κ.injective h)
    rw [hsd p t z r hz, hsd p' t' z' r' hz'] at h'
    obtain ⟨hzt, rfl⟩ := Prod.ext_iff.1 (he.injective h')
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eA.injective hzt)
    exact Prod.ext (Subtype.ext (θ.injective (Subtype.ext (hz.trans hz'.symm)))) rfl
  have hmeet₀ : ∀ q, side q ∈ range b₀ → q.2 = 0 := by
    rintro ⟨p, t⟩ h
    obtain ⟨z, r, -, hz⟩ := hrep p
    have h' : sd (p, t) ∈ range i₀ := (hb₀ _).1 h
    rwa [hsd p t z r hz, hmem₀] at h'
  have hmeet₁ : ∀ q, side q ∈ range b₁ → q.2 = 1 := by
    rintro ⟨p, t⟩ h
    obtain ⟨z, r, -, hz⟩ := hrep p
    have h' : sd (p, t) ∈ range i₁ := (hb₁ _).1 h
    rwa [hsd p t z r hz, hmem₁] at h'
  obtain ⟨H, hH₀, hHs, hH₁⟩ := exists_homeomorph_prod_of_boundary
    (hirr'.of_homeomorph κ).toManifold3 hnonempty b₀ b₁
    (κ.isEmbedding.comp ((IsEmbedding.inclusion inter_subset_right).comp θ.isEmbedding))
    (κ.isEmbedding.comp ((IsEmbedding.inclusion inter_subset_right).comp θ'.isEmbedding))
    (disjoint_left.2 fun w h h' => by
      obtain ⟨y, rfl⟩ := κ.surjective w
      exact disjoint_left.1 hd ((hb₀ y).1 h) ((hb₁ y).1 h'))
    side hinj_side
    (fun p => congrArg κ (Subtype.ext (by
      obtain ⟨z, r, -, hz⟩ := hrep p
      exact (hsd p 0 z r hz).trans hz.symm)))
    hside₁
    hmeet₀ hmeet₁
    hboundary
    (fun p => by
      rw [funext fun g => FundamentalGroup.map_comp_apply (κ : C(↥W, Y)) j₀ p g]
      refine (hκ _).comp ?_
      rw [funext fun g => FundamentalGroup.map_comp_apply
        (ContinuousMap.inclusion (inter_subset_right : range i₀ ∩ W ⊆ W))
        (θ : C(P', ↥(range i₀ ∩ W))) p g]
      exact (hπ₀ _).comp (FundamentalGroup.map_homeomorph_bijective θ p))
    (fun p => by
      rw [funext fun g => FundamentalGroup.map_comp_apply (κ : C(↥W, Y)) j₁ p g]
      refine (hκ _).comp ?_
      rw [funext fun g => FundamentalGroup.map_comp_apply
        (ContinuousMap.inclusion (inter_subset_right : range i₁ ∩ W ⊆ W))
        (θ' : C(Q', ↥(range i₁ ∩ W))) p g]
      exact (hπ₁ _).comp (FundamentalGroup.map_homeomorph_bijective θ' p))
  -- closing the product up along the collar
  have hout : ∀ p, i₀ p ∉ W → i₀ p ∈ range e := fun p hp => by
    obtain ⟨z, t, r, -, h⟩ := hcompl hp
    exact ⟨_, h⟩
  let Φ : P × I → X := fun q => if h : i₀ q.1 ∈ W
    then (κ.symm (H (θ.symm ⟨i₀ q.1, mem_range_self _, h⟩, q.2)) : X)
    else G (⟨i₀ q.1, hout q.1 h⟩, q.2)
  have hΦW : ∀ p t (h : i₀ p ∈ W),
      Φ (p, t) = (κ.symm (H (θ.symm ⟨i₀ p, mem_range_self _, h⟩, t)) : X) :=
    fun p t h => dif_pos h
  have hrep₀ : ∀ p, i₀ p ∈ e '' {q | |q.2| ≤ (1 : ℝ)} →
      ∃ z r, |r| ≤ (1 : ℝ) ∧ i₀ p = e (eA (z, 0), r) := fun p ⟨⟨s, r⟩, hr, h⟩ => by
    obtain ⟨⟨z, t⟩, rfl⟩ := eA.surjective s
    obtain rfl := (hmem₀ z t r).1 ⟨p, h.symm⟩
    exact ⟨z, r, hr, h.symm⟩
  have hΦe : ∀ p z r, |r| ≤ (1 : ℝ) → i₀ p = e (eA (z, 0), r) →
      ∀ t, Φ (p, t) = e (eA (z, t), r) := fun p z r hr hp t => by
    by_cases h : i₀ p ∈ W
    · have hr1 : |r| = 1 := hr.antisymm (not_lt.1 fun hlt => hnotW hlt (hp ▸ h))
      obtain ⟨b, hb, hbt⟩ := hsur z t r hr1
      rw [hΦW p t h, show θ.symm ⟨i₀ p, mem_range_self _, h⟩ = (b : P') from
        θ.symm_apply_eq.2 (Subtype.ext (hp.trans hb.symm)), hHs]
      exact (congrArg Subtype.val (κ.symm_apply_apply ⟨sd (b, t), hsdW _⟩)).trans hbt
    · show dite _ _ _ = _
      rw [dif_neg h, show (⟨i₀ p, hout p h⟩ : ↥(range e)) =
        ⟨e (eA (z, 0), r), mem_range_self _⟩ from Subtype.ext hp, hG]
  have hcover : ∀ p, i₀ p ∈ W ∨ i₀ p ∈ e '' {q | |q.2| ≤ (1 : ℝ)} := fun p => by
    by_cases h : i₀ p ∈ W
    · exact .inl h
    · obtain ⟨z, t, r, hr, hx⟩ := hcompl h
      exact .inr ⟨_, hr.le, hx⟩
  have hclosed : IsClosed (e '' {q | |q.2| ≤ (1 : ℝ)}) := by
    refine (IsCompact.image ?_ he.continuous).isClosed
    rw [show {q : ↥A × ℝ | |q.2| ≤ 1} = univ ×ˢ Icc (-1) 1 by ext q; simp [abs_le]]
    exact isCompact_univ.prod isCompact_Icc
  have hΦc : Continuous Φ := by
    let Z₁ : Set (P × I) := {q | i₀ q.1 ∈ W}
    let Z₂ : Set (P × I) := {q | i₀ q.1 ∈ e '' {q | |q.2| ≤ (1 : ℝ)}}
    have h1 : ContinuousOn Φ Z₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp (κ.symm.continuous.comp (H.continuous.comp
        ((θ.symm.continuous.comp ((i₀.continuous.comp (continuous_fst.comp
          continuous_subtype_val)).subtype_mk fun x => ⟨mem_range_self _, x.2⟩)).prodMk
          (continuous_snd.comp continuous_subtype_val))))).congr fun x => ?_
      exact (hΦW _ _ x.2).symm
    have h2 : ContinuousOn Φ Z₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (G.continuous.comp (((i₀.continuous.comp (continuous_fst.comp
        continuous_subtype_val)).subtype_mk fun x : ↥Z₂ => image_subset_range _ _ x.2).prodMk
          (continuous_snd.comp continuous_subtype_val))).congr fun x => ?_
      obtain ⟨z, r, hr, hp⟩ := hrep₀ _ x.2
      show G (⟨i₀ x.1.1, _⟩, x.1.2) = Φ x
      rw [show (⟨i₀ x.1.1, image_subset_range _ _ x.2⟩ : ↥(range e)) =
        ⟨e (eA (z, 0), r), mem_range_self _⟩ from Subtype.ext hp, hG]
      exact (hΦe _ z r hr hp x.1.2).symm
    have hu : Z₁ ∪ Z₂ = univ := eq_univ_of_forall fun q => hcover q.1
    rw [← continuousOn_univ, ← hu]
    exact h1.union_of_isClosed h2 (hWc.preimage (i₀.continuous.comp continuous_fst))
      (hclosed.preimage (i₀.continuous.comp continuous_fst))
  have hΦout : ∀ p t, i₀ p ∉ W →
      ∃ z r, |r| < (1 : ℝ) ∧ i₀ p = e (eA (z, 0), r) ∧ Φ (p, t) = e (eA (z, t), r) := by
    intro p t hp
    obtain ⟨z, t', r, hr, hx⟩ := hcompl hp
    obtain rfl := (hmem₀ z t' r).1 ⟨p, hx.symm⟩
    exact ⟨z, r, hr, hx.symm, hΦe p z r hr.le hx.symm t⟩
  have hΦb : Bijective Φ := by
    constructor
    · rintro ⟨p, t⟩ ⟨p', t'⟩ h
      by_cases hp : i₀ p ∈ W <;> by_cases hp' : i₀ p' ∈ W
      · rw [hΦW p t hp, hΦW p' t' hp'] at h
        obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (H.injective (κ.symm.injective (Subtype.ext h)))
        exact Prod.ext (h₀.injective (congrArg Subtype.val (θ.symm.injective h1))) rfl
      · obtain ⟨z, r, hr, -, hv⟩ := hΦout p' t' hp'
        rw [hv, hΦW p t hp] at h
        exact (hnotW hr (h ▸ Subtype.prop _)).elim
      · obtain ⟨z, r, hr, -, hv⟩ := hΦout p t hp
        rw [hv, hΦW p' t' hp'] at h
        exact (hnotW hr (h.symm ▸ Subtype.prop _)).elim
      · obtain ⟨z, r, -, hz, hv⟩ := hΦout p t hp
        obtain ⟨z', r', -, hz', hv'⟩ := hΦout p' t' hp'
        rw [hv, hv'] at h
        obtain ⟨hzt, rfl⟩ := Prod.ext_iff.1 (he.injective h)
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (eA.injective (Subtype.ext (congrArg Subtype.val hzt)))
        exact Prod.ext (h₀.injective (hz.trans hz'.symm)) rfl
    · intro x
      by_cases hx : x ∈ W
      · set v := H.symm (κ ⟨x, hx⟩) with hv
        obtain ⟨p, hp⟩ := (θ v.1).2.1
        refine ⟨(p, v.2), ?_⟩
        have hpW : i₀ p ∈ W := hp ▸ (θ v.1).2.2
        rw [hΦW p v.2 hpW, show θ.symm ⟨i₀ p, mem_range_self _, hpW⟩ = v.1 from
          θ.symm_apply_eq.2 (Subtype.ext hp), hv, H.apply_symm_apply, κ.symm_apply_apply]
      · obtain ⟨z, t, r, hr, rfl⟩ := hcompl hx
        obtain ⟨p, hp⟩ := (hmem₀ z 0 r).2 rfl
        exact ⟨(p, t), hΦe p z r hr.le hp t⟩
  let ΦH : P × I ≃ₜ X := hΦc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦb)
  refine ⟨ΦH, fun p => ?_, ?_⟩
  · show Φ (p, 0) = i₀ p
    by_cases hp : i₀ p ∈ W
    · rw [hΦW p 0 hp, hH₀]
      exact (congrArg Subtype.val (κ.symm_apply_apply _)).trans
        (congrArg Subtype.val (θ.apply_symm_apply ⟨i₀ p, mem_range_self _, hp⟩))
    · obtain ⟨z, r, -, hz, hv⟩ := hΦout p 0 hp
      rw [hv, hz]
  show range (fun p => Φ (p, 1)) = range i₁
  refine Subset.antisymm (range_subset_iff.2 fun p => ?_) fun x hx => ?_
  · by_cases hp : i₀ p ∈ W
    · obtain ⟨q, hq⟩ := hH₁.subset (mem_range_self (θ.symm ⟨i₀ p, mem_range_self _, hp⟩))
      rw [hΦW p 1 hp, ← show b₁ q = _ from hq,
        show (κ.symm (b₁ q) : X) = θ' q from congrArg Subtype.val (κ.symm_apply_apply (j₁ q))]
      exact (θ' q).2.1
    · obtain ⟨z, r, -, -, hv⟩ := hΦout p 1 hp
      rw [hv, hmem₁]
  · by_cases hxW : x ∈ W
    · obtain ⟨p', hp'⟩ := hH₁.superset ((hb₁ ⟨x, hxW⟩).2 hx)
      obtain ⟨p, hp⟩ := (θ p').2.1
      have hpW : i₀ p ∈ W := hp ▸ (θ p').2.2
      refine ⟨p, ?_⟩
      show Φ (p, 1) = x
      rw [hΦW p 1 hpW, show θ.symm ⟨i₀ p, mem_range_self _, hpW⟩ = p' from
        θ.symm_apply_eq.2 (Subtype.ext hp), show H (p', 1) = _ from hp', κ.symm_apply_apply]
    · obtain ⟨z, t, r, hr, rfl⟩ := hcompl hxW
      obtain rfl := (hmem₁ z t r).1 hx
      obtain ⟨p, hp⟩ := (hmem₀ z 0 r).2 rfl
      exact ⟨p, hΦe p z r hr.le hp 1⟩

end Manifold3

end
