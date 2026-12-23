/-
A band whose ends carry the fundamental groups of its components is a product, so the class fibres.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.ThurstonNorm.Proofs.BandBundle
import Canon.Manifold3.ThurstonNorm.Proofs.BandGeometry.Component
import Canon.Manifold3.ThurstonNorm.Proofs.ProductRecognition.Homeomorph

/-!
# A band whose ends carry its groups is a product

Let a smooth map to the circle of a compact oriented irreducible 3-manifold be regular, boundary
included, at the ends of an arc.  Suppose that every component of the band over the arc meets each
end in a connected surface carrying its fundamental group, injecting into that of the manifold and
not trivial, and that the band meets the boundary of the manifold in a product from one end to the
other.  Then the band is a product between its ends, and if the map is a product over the other
arc its class fibers over the circle.

## Main results

* `Circle.exists_homeomorph_prod_component`: one component of the band.
* `Circle.exists_band_prod`: the whole band.
* `Manifold3.fibersOverCircle_of_band_ends`
-/

open Set Topology Real Function
open scoped unitInterval Manifold ContDiff

namespace Circle

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {F : C(N, Circle)}
  (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ)) {a b : ℝ} (hab : a < b) (hb : b < a + 1)
  (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
    ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0)

include hF hab hb hreg in
/-- An end of a component of a band is a marked surface, whose boundary is on that of the
manifold. -/
private theorem exists_markedSurface_end (o : Manifold.Orientation (𝓡∂ 3) N) {y : N}
    (hy : y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) {c : ℝ}
    (hc : c = a ∨ c = b) :
    ∃ (T : Canon.MarkedSurface) (h : T.carrier ≃ₜ ↥(connectedComponentIn
        (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
          F ⁻¹' {Circle.exp (2 * π * c)})),
      ∀ t, t ∈ T.boundary ↔ (h t : N) ∈ (𝓡∂ 3).boundary N := by
  have hfib := isSmoothTwoSidedSurface_fibre hF _ (hreg c hc)
  have hcl : IsClosed (connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}) := (isClosed_component hy).inter hfib.1
  have hcW : F ⁻¹' {Circle.exp (2 * π * c)} ⊆
      F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) := fun x hx =>
    ⟨c, by rcases hc with rfl | rfl <;> constructor <;> linarith, hx.symm⟩
  have hS := hfib.of_isClosed inter_subset_right hcl (by
    convert (isClosed_band_diff_component hF hab hb hreg hy).inter hfib.1 using 1
    ext x
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨hcW h1, fun h => h2 ⟨h, h1⟩⟩, h1⟩,
      fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, fun h => h2 h.1⟩⟩)
  obtain ⟨T, h, -, hb'⟩ := hS.exists_markedSurface hcl.isCompact o.toOther
  refine ⟨T, h, fun t => ?_⟩
  rw [← h.injective.mem_set_image (s := T.boundary), hb', hS.mem_boundary_iff,
    Canon.manifoldBoundary_eq_boundary]

include hF hab hb hreg in
/-- **A component of a band is a product** from its lower end, by a homeomorphism that is the
identity on that end and sends the other one onto the upper end. -/
theorem exists_homeomorph_prod_component (o : Manifold.Orientation (𝓡∂ 3) N)
    (hN : Manifold3.IsIrreducible N) {y : N}
    (hy : y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))
    (side : C(↥(F ⁻¹' {Circle.exp (2 * π * a)} ∩ (𝓡∂ 3).boundary N) × I, N))
    (hsi : Injective side)
    (hsr : range side = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) ∩
      (𝓡∂ 3).boundary N)
    (hs0 : ∀ x, side (x, 0) = x)
    (hs1 : range (fun x => side (x, 1)) =
      F ⁻¹' {Circle.exp (2 * π * b)} ∩ (𝓡∂ 3).boundary N)
    (hconn : ∀ c, c = a ∨ c = b → IsPathConnected (connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}))
    (hbij : ∀ c, c = a ∨ c = b → ∀ x : ↥(connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}),
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left :
        C(↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
            F ⁻¹' {Circle.exp (2 * π * c)}),
          ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y))) x))
    (hinj : ∀ c, c = a ∨ c = b → ∀ x : ↥(connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}),
      Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
          F ⁻¹' {Circle.exp (2 * π * c)}), N)) x))
    (hne : ∀ x : ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))
      y ∩ F ⁻¹' {Circle.exp (2 * π * a)}), Nontrivial (FundamentalGroup _ x)) :
    ∃ H : ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
          F ⁻¹' {Circle.exp (2 * π * a)}) × I ≃ₜ
        ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y),
      (∀ x, (H (x, 0) : N) = x) ∧
      range (fun x => (H (x, 1) : N)) = connectedComponentIn
          (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * b)} := by
  set W := F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)
  set W₀ := connectedComponentIn W y
  have : CompactSpace ↥W₀ := isCompact_iff_compactSpace.1 (isClosed_component hy).isCompact
  have : ConnectedSpace ↥W₀ :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy)
  obtain ⟨P, hP, hPb⟩ := exists_markedSurface_end hF hab hb hreg o hy (c := a) (.inl rfl)
  obtain ⟨Q, hQ, hQb⟩ := exists_markedSurface_end hF hab hb hreg o hy (c := b) (.inr rfl)
  have := isConnected_iff_connectedSpace.1 (hconn a (.inl rfl)).isConnected
  have := isConnected_iff_connectedSpace.1 (hconn b (.inr rfl)).isConnected
  have : ConnectedSpace P.carrier := hP.symm.surjective.connectedSpace hP.symm.continuous
  have : ConnectedSpace Q.carrier := hQ.symm.surjective.connectedSpace hQ.symm.continuous
  let i₀ : C(P.carrier, ↥W₀) := (ContinuousMap.inclusion
    (inter_subset_left : W₀ ∩ F ⁻¹' {Circle.exp (2 * π * a)} ⊆ W₀)).comp (hP : C(_, _))
  let i₁ : C(Q.carrier, ↥W₀) := (ContinuousMap.inclusion
    (inter_subset_left : W₀ ∩ F ⁻¹' {Circle.exp (2 * π * b)} ⊆ W₀)).comp (hQ : C(_, _))
  have hi₀ : IsEmbedding i₀ :=
    (IsEmbedding.inclusion (t := W₀) inter_subset_left).comp hP.isEmbedding
  have hi₁ : IsEmbedding i₁ :=
    (IsEmbedding.inclusion (t := W₀) inter_subset_left).comp hQ.isEmbedding
  have hπ₀ : ∀ x, Bijective (FundamentalGroup.map i₀ x) := fun x => by
    rw [funext fun g => FundamentalGroup.map_comp_apply (ContinuousMap.inclusion
      (inter_subset_left : W₀ ∩ F ⁻¹' {Circle.exp (2 * π * a)} ⊆ W₀))
      (hP : C(_, _)) x g]
    exact (hbij a (.inl rfl) (hP x)).comp (FundamentalGroup.map_homeomorph_bijective hP x)
  have hπ₁ : ∀ x, Bijective (FundamentalGroup.map i₁ x) := fun x => by
    rw [funext fun g => FundamentalGroup.map_comp_apply (ContinuousMap.inclusion
      (inter_subset_left : W₀ ∩ F ⁻¹' {Circle.exp (2 * π * b)} ⊆ W₀))
      (hQ : C(_, _)) x g]
    exact (hbij b (.inr rfl) (hQ x)).comp (FundamentalGroup.map_homeomorph_bijective hQ x)
  have hPne : ∀ x : P.carrier, Nontrivial (FundamentalGroup P.carrier x) := fun x =>
    have := hne (hP x)
    (Equiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective hP x)).nontrivial
  -- a column of the side lies in one component
  have hcol : ∀ (x : ↥(F ⁻¹' {Circle.exp (2 * π * a)} ∩ (𝓡∂ 3).boundary N)) (t : I),
      connectedComponentIn W (side (x, t)) = connectedComponentIn W x := fun x t => by
    have h := (isPreconnected_range (by fun_prop : Continuous fun u : I => side (x, u))
      ).subset_connectedComponentIn ⟨0, rfl⟩
      (range_subset_iff.2 fun u => (hsr.subset (mem_range_self (x, u))).1)
    simp only [hs0] at h
    exact (connectedComponentIn_eq (h ⟨t, rfl⟩)).symm
  have hmem : ∀ z, z ∈ W → (z ∈ W₀ ↔ connectedComponentIn W z = W₀) := fun z hz =>
    ⟨fun h => (connectedComponentIn_eq h).symm, fun h => h ▸ mem_connectedComponentIn hz⟩
  let q : P.boundary → ↥(F ⁻¹' {Circle.exp (2 * π * a)} ∩ (𝓡∂ 3).boundary N) := fun p =>
    ⟨hP p.1, (hP p.1).2.2, (hPb p.1).1 p.2⟩
  have hqc : Continuous q :=
    (continuous_subtype_val.comp (hP.continuous.comp continuous_subtype_val)).subtype_mk _
  have hqi : Injective q := fun p p' h => by
    have h0 : (q p).1 = (q p').1 := by rw [h]
    exact Subtype.ext (hP.injective (Subtype.ext h0))
  have hqW : ∀ p, connectedComponentIn W (q p) = W₀ := fun p =>
    (connectedComponentIn_eq (hP p.1).2.1).symm
  have hsW : ∀ p t, side (q p, t) ∈ W₀ := fun p t =>
    (hmem _ (hsr.subset (mem_range_self _)).1).2 ((hcol _ t).trans (hqW p))
  have hq : ∀ x : ↥(F ⁻¹' {Circle.exp (2 * π * a)} ∩ (𝓡∂ 3).boundary N), (x : N) ∈ W₀ →
      ∃ p, q p = x := fun x hx => by
    refine ⟨⟨hP.symm ⟨x, hx, x.2.1⟩, (hPb _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [hP.apply_symm_apply]
      exact x.2.2
    · show ((hP (hP.symm _)) : N) = x
      rw [hP.apply_symm_apply]
  have hsq : ∀ z ∈ W₀, z ∈ (𝓡∂ 3).boundary N → ∃ p t, side (q p, t) = z := fun z hz hzb => by
    obtain ⟨⟨x, t⟩, rfl⟩ := hsr.ge ⟨connectedComponentIn_subset W y hz, hzb⟩
    obtain ⟨p, rfl⟩ := hq x ((hmem _ (hs0 x ▸ (hsr.subset (mem_range_self (x, 0))).1)).2
      ((hcol x t).symm.trans (connectedComponentIn_eq hz).symm))
    exact ⟨p, t, rfl⟩
  let sd : C(P.boundary × I, ↥W₀) := ⟨fun z => ⟨side (q z.1, z.2), hsW z.1 z.2⟩,
    (side.continuous.comp ((hqc.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  have htop : ∀ p, side (q p, 1) ∈ F ⁻¹' {Circle.exp (2 * π * b)} ∩ (𝓡∂ 3).boundary N := fun p =>
    hs1.subset ⟨q p, rfl⟩
  let β₀ : P.boundary → Q.boundary := fun p =>
    ⟨hQ.symm ⟨side (q p, 1), hsW p 1, (htop p).1⟩,
      (hQb _).2 (by rw [hQ.apply_symm_apply]; exact (htop p).2)⟩
  have hβc : Continuous β₀ :=
    (hQ.symm.continuous.comp ((side.continuous.comp
      (hqc.prodMk continuous_const)).subtype_mk _)).subtype_mk _
  have hβv : ∀ p, (hQ (β₀ p).1 : N) = side (q p, 1) := fun p =>
    congrArg Subtype.val (hQ.apply_symm_apply _)
  have hβb : Bijective β₀ := by
    refine ⟨fun p p' h => hqi (congrArg Prod.fst (hsi (show side (q p, 1) = side (q p', 1) by
      rw [← hβv, ← hβv, h]))), fun v => ?_⟩
    obtain ⟨x, hx⟩ := hs1.ge (show (hQ v.1 : N) ∈ _ from ⟨(hQ v.1).2.2, (hQb v.1).1 v.2⟩)
    obtain ⟨p, rfl⟩ := hq x ((hmem _ (hs0 x ▸ (hsr.subset (mem_range_self (x, 0))).1)).2 (by
      rw [← hcol x 1, show side (x, 1) = (hQ v.1 : N) from hx]
      exact (connectedComponentIn_eq (hQ v.1).2.1).symm))
    exact ⟨p, Subtype.ext (hQ.injective (Subtype.ext ((hβv p).trans hx)))⟩
  have hPc : IsClosed P.boundary := by
    rw [show P.boundary = Canon.manifoldBoundary 2 P.carrier from
      Canon.manifoldBoundary_eq_boundary.symm]
    exact Canon.isClosed_manifoldBoundary
  have : CompactSpace P.boundary := isCompact_iff_compactSpace.1 hPc.isCompact
  let β : P.boundary ≃ₜ Q.boundary :=
    hβc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective β₀ hβb)
  have hsd : IsEmbedding sd :=
    (sd.continuous.isClosedEmbedding fun z z' h => by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hsi (congrArg (fun w : ↥W₀ => (w : N)) h))
      exact Prod.ext (hqi e1) e2).isEmbedding
  have hne₁ := nontrivial_fundamentalGroup_upper_end hF hab hb hreg hy hbij
    (hP (Classical.arbitrary P.carrier)) (hne _)
  have hnec : ∀ c, c = a ∨ c = b → ∀ x : ↥(W₀ ∩ F ⁻¹' {Circle.exp (2 * π * c)}),
      Nontrivial (FundamentalGroup _ x) := by
    rintro c (rfl | rfl)
    exacts [hne, hne₁]
  have hdisj : Disjoint (range i₀) (range i₁) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have e : ((hP u : ↥(W₀ ∩ _)) : N) = hQ v := congrArg Subtype.val hv.symm
    obtain ⟨n, hn⟩ := MappingTorusB.exp_two_pi_mul_eq_iff.1
      ((show F (hP u) = Circle.exp (2 * π * a) from (hP u).2.2).symm.trans
        ((congrArg F e).trans (hQ v).2.2))
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have : 0 < n := by exact_mod_cast h1
    have : n < 1 := by exact_mod_cast h2
    omega
  have hside0 : range sd ∩ range i₀ ⊆ i₀ '' P.boundary := by
    rintro _ ⟨⟨⟨p, t⟩, hz⟩, u, rfl⟩
    refine ⟨u, (hPb u).2 ?_, rfl⟩
    rw [show ((hP u : ↥(W₀ ∩ _)) : N) = side (q p, t) from congrArg Subtype.val hz.symm]
    exact (hsr.subset (mem_range_self _)).2
  have hside1 : range sd ∩ range i₁ ⊆ i₁ '' Q.boundary := by
    rintro _ ⟨⟨⟨p, t⟩, hz⟩, u, rfl⟩
    refine ⟨u, (hQb u).2 ?_, rfl⟩
    rw [show ((hQ u : ↥(W₀ ∩ _)) : N) = side (q p, t) from congrArg Subtype.val hz.symm]
    exact (hsr.subset (mem_range_self _)).2
  have hbd : Canon.manifoldBoundary 3 ↥W₀ = range i₀ ∪ range sd ∪ range i₁ := by
    ext z
    rw [mem_manifoldBoundary_component_iff hF hab hb hreg hy,
      Canon.manifoldBoundary_eq_boundary]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inl ⟨hP.symm ⟨z, z.2, h⟩,
          Subtype.ext (congrArg Subtype.val (hP.apply_symm_apply ⟨z, z.2, h⟩) :)⟩)
      · exact .inr ⟨hQ.symm ⟨z, z.2, h⟩,
          Subtype.ext (congrArg Subtype.val (hQ.apply_symm_apply ⟨z, z.2, h⟩) :)⟩
      · obtain ⟨p, t, hpt⟩ := hsq z z.2 h
        exact .inl (.inr ⟨(p, t), Subtype.ext hpt⟩)
    · rintro ((⟨u, rfl⟩ | ⟨⟨p, t⟩, rfl⟩) | ⟨v, rfl⟩)
      · exact .inl (hP u).2.2
      · exact .inr (.inr (hsr.subset (mem_range_self (q p, t))).2)
      · exact .inr (.inl (hQ v).2.2)
  obtain ⟨g, H, h0, h1, -⟩ := Canon.exists_homeomorph_prod_of_ends
    (isIrreducible_component hF hab hb hreg hy hN
      (fun c hc => (hconn c hc).isConnected.isPreconnected) hinj hnec)
    (isOrientableManifold_component hF hab hb hreg hy o) hPne i₀ i₁ β sd hi₀ hi₁ hsd
    (fun p => Subtype.ext (hs0 (q p))) (fun p => Subtype.ext (hβv p).symm)
    hdisj hside0 hside1 hbd hπ₀ hπ₁
  refine ⟨(hP.symm.prodCongr (Homeomorph.refl I)).trans H, fun x => ?_, Set.ext fun z => ?_⟩
  · show (H (hP.symm x, 0) : N) = x
    rw [h0]
    exact congrArg Subtype.val (hP.apply_symm_apply x)
  · constructor
    · rintro ⟨x, rfl⟩
      show (H (hP.symm x, 1) : N) ∈ _
      rw [h1]
      exact (hQ _).2
    · intro hz
      refine ⟨hP (g.symm (hQ.symm ⟨z, hz⟩)), ?_⟩
      show (H (hP.symm (hP _), 1) : N) = z
      rw [hP.symm_apply_apply, h1, g.apply_symm_apply]
      exact congrArg Subtype.val (hQ.apply_symm_apply ⟨z, hz⟩)

include hF hab hb hreg in
/-- **A band whose ends carry the groups of its components is a product** from its lower end,
starting at the inclusion and ending on the upper end. -/
theorem exists_band_prod (o : Manifold.Orientation (𝓡∂ 3) N) (hN : Manifold3.IsIrreducible N)
    (side : C(↥(F ⁻¹' {Circle.exp (2 * π * a)} ∩ (𝓡∂ 3).boundary N) × I, N))
    (hsi : Injective side)
    (hsr : range side = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) ∩
      (𝓡∂ 3).boundary N)
    (hs0 : ∀ x, side (x, 0) = x)
    (hs1 : range (fun x => side (x, 1)) =
      F ⁻¹' {Circle.exp (2 * π * b)} ∩ (𝓡∂ 3).boundary N)
    (hconn : ∀ y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b), ∀ c, c = a ∨ c = b →
      IsPathConnected (connectedComponentIn
        (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
          F ⁻¹' {Circle.exp (2 * π * c)}))
    (hbij : ∀ y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b), ∀ c, c = a ∨ c = b →
      ∀ x : ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}),
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left :
        C(↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
            F ⁻¹' {Circle.exp (2 * π * c)}),
          ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y))) x))
    (hinj : ∀ y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b), ∀ c, c = a ∨ c = b →
      ∀ x : ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}),
      Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
          F ⁻¹' {Circle.exp (2 * π * c)}), N)) x))
    (hne : ∀ y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b),
      ∀ x : ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))
        y ∩ F ⁻¹' {Circle.exp (2 * π * a)}), Nontrivial (FundamentalGroup _ x)) :
    ∃ H : C(↥(F ⁻¹' {Circle.exp (2 * π * a)}) × I, N), Injective H ∧
      range H = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) ∧
      (∀ x, H (x, 0) = x) ∧
      range (fun x => H (x, 1)) = F ⁻¹' {Circle.exp (2 * π * b)} := by
  set W := F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)
  let B := F ⁻¹' {Circle.exp (2 * π * a)}
  let 𝒞 := {C : Set N // ∃ y ∈ W, connectedComponentIn W y = C}
  have hex : ∀ C : 𝒞, ∃ H : ↥(C.1 ∩ B) × I ≃ₜ ↥C.1, (∀ x, (H (x, 0) : N) = x) ∧
      range (fun x => (H (x, 1) : N)) = C.1 ∩ F ⁻¹' {Circle.exp (2 * π * b)} := by
    rintro ⟨_, y, hy, rfl⟩
    exact exists_homeomorph_prod_component hF hab hb hreg o hN hy side hsi hsr hs0 hs1
      (hconn y hy) (hbij y hy) (hinj y hy) (hne y hy)
  choose Hc hHc0 hHc1 using hex
  have hBW : ∀ x : ↥B, (x : N) ∈ W := fun x => ⟨a, ⟨le_rfl, hab.le⟩, x.2.symm⟩
  let K : ↥B → 𝒞 := fun x => ⟨connectedComponentIn W x, x, hBW x, rfl⟩
  let H₀ : ↥B × I → N := fun p =>
    (Hc (K p.1) (⟨p.1, mem_connectedComponentIn (hBW p.1), p.1.2⟩, p.2)).1
  have hK : ∀ (x : ↥B) (C : 𝒞), (x : N) ∈ C.1 → K x = C := by
    rintro x ⟨_, y, hy, rfl⟩ hx
    exact Subtype.ext (connectedComponentIn_eq hx).symm
  have hH : ∀ (p : ↥B × I) (C : 𝒞) (h : (p.1 : N) ∈ C.1),
      H₀ p = (Hc C (⟨p.1, h, p.1.2⟩, p.2)).1 := fun p C h => by
    obtain rfl := hK p.1 C h
    rfl
  have hHc : Continuous H₀ := continuous_iff_continuousAt.2 fun p => by
    let D : Set (↥B × I) := {r | (r.1 : N) ∈ connectedComponentIn W p.1}
    have hD : IsOpen D := by
      have h := (isClosed_band_diff_component hF hab hb hreg (hBW p.1)).isOpen_compl.preimage
        (continuous_subtype_val.comp (continuous_fst (X := ↥B) (Y := I)))
      convert h using 1
      ext r
      exact ⟨fun hr h' => h'.2 hr, fun h' => by_contra fun hr => h' ⟨hBW r.1, hr⟩⟩
    refine ContinuousOn.continuousAt ?_ (hD.mem_nhds (mem_connectedComponentIn (hBW p.1)))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp ((Hc (K p.1)).continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
        fun r => ⟨r.2, r.1.1.2⟩).prodMk (continuous_snd.comp continuous_subtype_val)))).congr
      fun r => (hH r.1 (K p.1) r.2).symm
  refine ⟨⟨H₀, hHc⟩, fun p r (h : H₀ p = H₀ r) => ?_, ?_, fun x => hHc0 _ _, ?_⟩
  · have hpr : K p.1 = K r.1 := by
      have h1 : H₀ p ∈ (K p.1).1 := (Hc _ _).2
      have h2 : H₀ r ∈ (K r.1).1 := (Hc _ _).2
      exact Subtype.ext ((connectedComponentIn_eq h1).trans
        ((congrArg _ h).trans (connectedComponentIn_eq h2).symm))
    have hr : (r.1 : N) ∈ (K p.1).1 := hpr ▸ mem_connectedComponentIn (hBW r.1)
    rw [hH r (K p.1) hr] at h
    have := (Hc (K p.1)).injective (Subtype.ext h)
    exact Prod.ext (Subtype.ext (congrArg (fun w => (w.1 : N)) this))
      (congrArg (fun w => w.2) this)
  · refine Subset.antisymm (range_subset_iff.2 fun p => ?_) fun z hz => ?_
    · exact connectedComponentIn_subset W _ (Hc (K p.1) _).2
    · let C : 𝒞 := ⟨connectedComponentIn W z, z, hz, rfl⟩
      obtain ⟨⟨x, t⟩, hxt⟩ := (Hc C).surjective ⟨z, mem_connectedComponentIn hz⟩
      exact ⟨(⟨x, x.2.2⟩, t), (hH _ C x.2.1).trans (congrArg Subtype.val hxt)⟩
  · refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun z hz => ?_
    · exact ((hHc1 (K x)).subset ⟨⟨x, mem_connectedComponentIn (hBW x), x.2⟩, rfl⟩).2
    · have hzW : z ∈ W := ⟨b, ⟨hab.le, le_rfl⟩, hz.symm⟩
      let C : 𝒞 := ⟨connectedComponentIn W z, z, hzW, rfl⟩
      obtain ⟨x, hx⟩ := (hHc1 C).ge ⟨mem_connectedComponentIn hzW, hz⟩
      exact ⟨⟨x, x.2.2⟩, (hH _ C x.2.1).trans hx⟩

end Circle

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **A map with a band carried by its ends makes the class fibred.**  Let a smooth map inducing a
class on a compact oriented irreducible 3-manifold be regular, boundary included, at the ends of
an arc and a product over the other arc.  If every component of the band over the arc meets each
end in a connected surface that carries its fundamental group, injects into that of the manifold
and is not simply connected, and the band meets the boundary in a product from end to end, then
the class fibers over the circle. -/
theorem fibersOverCircle_of_band_ends (o : Manifold.Orientation (𝓡∂ 3) N) (hN : IsIrreducible N)
    {x₀ : N} {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (F : C(N, Circle))
    (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ))
    (hφ : ∀ γ, Circle.windingNumber (F x₀) (FundamentalGroup.map F x₀ γ) = φ γ)
    {a b : ℝ} (hab : a < b) (hb : b < a + 1)
    (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
      ∃ X : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) F x X ≠ 0)
    {S : Type*} [TopologicalSpace S] {U : Set Circle} (h : ↥(F ⁻¹' U) ≃ₜ ↥U × S)
    (hh : ∀ x, ((h x).1 : Circle) = F x)
    (hU : MapsTo (fun t : ℝ => Circle.exp (2 * π * t)) (Icc b (a + 1)) U)
    (side : C(↥(F ⁻¹' {Circle.exp (2 * π * a)} ∩ (𝓡∂ 3).boundary N) × I, N))
    (hsi : Injective side)
    (hsr : range side = F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b) ∩
      (𝓡∂ 3).boundary N)
    (hs0 : ∀ x, side (x, 0) = x)
    (hs1 : range (fun x => side (x, 1)) =
      F ⁻¹' {Circle.exp (2 * π * b)} ∩ (𝓡∂ 3).boundary N)
    (hconn : ∀ y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b), ∀ c, c = a ∨ c = b →
      IsPathConnected (connectedComponentIn
        (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
          F ⁻¹' {Circle.exp (2 * π * c)}))
    (hbij : ∀ y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b), ∀ c, c = a ∨ c = b →
      ∀ x : ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}),
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left :
        C(↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
            F ⁻¹' {Circle.exp (2 * π * c)}),
          ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y))) x))
    (hinj : ∀ y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b), ∀ c, c = a ∨ c = b →
      ∀ x : ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}),
      Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
          F ⁻¹' {Circle.exp (2 * π * c)}), N)) x))
    (hne : ∀ y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b),
      ∀ x : ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))
        y ∩ F ⁻¹' {Circle.exp (2 * π * a)}), Nontrivial (FundamentalGroup _ x)) :
    FibersOverCircle φ := by
  obtain ⟨H, hHi, hHr, hH0, hH1⟩ :=
    Circle.exists_band_prod hF hab hb hreg o hN side hsi hsr hs0 hs1 hconn hbij hinj hne
  obtain ⟨c, hc⟩ :=
    Circle.exists_hasChiMinus_fibre o (g := F) hF _ (hreg a (.inl rfl))
  exact fibersOverCircle_of_band F hφ hab hb h hh hU H hHi hHr hH0 hH1 hc

end Manifold3
