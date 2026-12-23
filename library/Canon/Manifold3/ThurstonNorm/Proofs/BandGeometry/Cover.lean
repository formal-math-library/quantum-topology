/-
A band with retracting levels in the universal cover makes the class fibred.
-/
import Canon.Lemmas.Covering.BandRetract
import Canon.Lemmas.Topology.ProductOneEnd
import Canon.Manifold3.ThurstonNorm.Proofs.BandGeometry.Assembly
import Canon.Manifold3.ThurstonNorm.Proofs.BandGeometry.Side
import Canon.Manifold3.ThurstonNorm.Proofs.PositivePiece.LiftedLevel

/-!
# Bands with retracting levels in the universal cover

Let the universal cover of a manifold be the product of a connected non-compact space and the
line, and let the levels of the lift of a map to the circle over the ends of an arc retract.  An
end of a component of the band over the arc carries the group of the component and injects into
that of the manifold.  It is not simply connected: otherwise a level would be compact and would cut
the cover into two parts, neither in a compact set.  So if the band meets the boundary in annuli
the class fibres.

## Main results

* `IsCoveringMap.nontrivial_fundamentalGroup_image_level`
* `Circle.exists_homeomorph_prod_liftedLevel`: a forward map makes the cover a product.
* `Manifold3.fibersOverCircle_of_band_cover`
-/

open Set Topology Real Function
open scoped unitInterval Manifold ContDiff

/-- Bijectivity on fundamental groups of an inclusion passes to equal sets. -/
private theorem bijective_map_inclusion_congr {Z : Type*} [TopologicalSpace Z] {A A' B B' : Set Z}
    (hA : A = A') (hB : B = B') {h : A ⊆ B} {h' : A' ⊆ B'}
    (H : ∀ y, Bijective (FundamentalGroup.map (ContinuousMap.inclusion h') y)) (y : A) :
    Bijective (FundamentalGroup.map (ContinuousMap.inclusion h) y) := by
  subst hA hB
  exact H y

/-- Injectivity on fundamental groups of a subset passes to equal sets. -/
private theorem injective_map_val_congr {Z : Type*} [TopologicalSpace Z] {A A' : Set Z}
    (hA : A = A') (H : ∀ y, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A', Z)) y)) (y : A) :
    Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Z)) y) := by
  subst hA
  exact H y

namespace IsCoveringMap

variable {X N P : Type*} [TopologicalSpace X] [TopologicalSpace N] [TopologicalSpace P]
  [ConnectedSpace P] [NoncompactSpace P] [SimplyConnectedSpace X] {p : X → N} {L : X → ℝ}
  {F : N → Circle}

/-- **A compact image of a retracting level is not simply connected**, if the covering space is
the product of a connected non-compact space and the line. -/
theorem nontrivial_fundamentalGroup_image_level (hp : IsCoveringMap p) (hL : Continuous L)
    (hLF : ∀ x, Circle.exp (2 * π * L x) = F (p x)) (e : X ≃ₜ P × ℝ) {t : ℝ}
    (ht : (L ⁻¹' {t}).IsRetractOf univ) (hlev : ∀ k : ℤ, ∃ x, L x = t + k)
    (hc : IsCompact (p '' (L ⁻¹' {t}))) (y : ↥(p '' (L ⁻¹' {t}))) :
    Nontrivial (FundamentalGroup _ y) := by
  by_contra hnt
  have : Subsingleton (FundamentalGroup ↥(p '' (L ⁻¹' {t})) y) :=
    not_nontrivial_iff_subsingleton.1 hnt
  have hK : IsPathConnected (L ⁻¹' {t}) := ht.isSimplyConnected.isPathConnected
  have : PathConnectedSpace ↥(p '' (L ⁻¹' {t})) :=
    isPathConnected_iff_pathConnectedSpace.1 (hK.image hp.continuous)
  -- the level has one point over each point
  have hinj : InjOn p (L ⁻¹' {t}) := fun x hx x' hx' hxx' => by
    obtain ⟨β, hβ⟩ := hK.joinedIn x hx x' hx'
    let δ : Path (⟨p x, mem_image_of_mem p hx⟩ : ↥(p '' (L ⁻¹' {t})))
        ⟨p x, mem_image_of_mem p hx⟩ :=
      { toFun := fun s => ⟨p (β s), mem_image_of_mem p (hβ s)⟩
        continuous_toFun := (hp.continuous.comp β.continuous).subtype_mk _
        source' := Subtype.ext (congrArg p β.source)
        target' := Subtype.ext ((congrArg p β.target).trans hxx'.symm) }
    have : Subsingleton (FundamentalGroup ↥(p '' (L ⁻¹' {t})) ⟨p x, mem_image_of_mem p hx⟩) :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y _).symm.toEquiv.subsingleton
    obtain ⟨H⟩ := Path.Homotopic.Quotient.exact
      (Subsingleton.elim (α := FundamentalGroup ↥(p '' (L ⁻¹' {t})) ⟨p x, mem_image_of_mem p hx⟩)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl _))))
    obtain ⟨G⟩ := (hp.homotopicRel_iff_comp (f₀ := (β : C(I, X))) (f₁ := ContinuousMap.const I x)
      ⟨0, Or.inl rfl, β.source⟩).2
      ⟨H.compContinuousMap (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(p '' (L ⁻¹' {t})), N))⟩
    have h1 := (G.eq_fst 0 (Or.inr rfl)).symm.trans (G.eq_snd 0 (Or.inr rfl))
    exact (β.target.symm.trans h1).symm
  -- so it is compact
  let π₀ : (L ⁻¹' {t}) → ↥(p '' (L ⁻¹' {t})) := fun x => ⟨p x, mem_image_of_mem p x.2⟩
  have hπc : Continuous π₀ := (hp.continuous.comp continuous_subtype_val).subtype_mk _
  have hπo : IsOpenMap π₀ := fun O hO => by
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    have hO'' : IsOpen (O' ∩ {x | |L x - t| < 1}) :=
      hO'.inter (isOpen_lt (hL.sub continuous_const).abs continuous_const)
    refine isOpen_induced_iff.2 ⟨_, hp.isOpenMap _ hO'', ?_⟩
    ext z
    constructor
    · rintro ⟨w, ⟨hwO, hw⟩, hwz⟩
      obtain ⟨x, hx, hxz⟩ := z.2
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 ((hLF w).trans ((congrArg F (hwz.trans hxz.symm)).trans
        (hLF x).symm))
      have hwk : L w = t + k :=
        mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (by rw [hk, show L x = t from hx]; ring)
      have hk0 : k = 0 := by
        have : |(k : ℝ)| < 1 := by
          have h : |L w - t| < 1 := hw
          rwa [hwk, add_sub_cancel_left] at h
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      have hwK : w ∈ (L ⁻¹' {t}) := by
        show L w = t
        rw [hwk, hk0, Int.cast_zero, add_zero]
      exact ⟨⟨w, hwK⟩, hwO, Subtype.ext hwz⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, by simp [show L x.1 = t from x.2]⟩, rfl⟩
  have : CompactSpace ↥(p '' (L ⁻¹' {t})) := isCompact_iff_compactSpace.1 hc
  let h := (Equiv.ofBijective π₀ ⟨fun x x' hxx' => Subtype.ext
    (hinj x.2 x'.2 (congrArg Subtype.val hxx')), fun ⟨_, x, hx, hxz⟩ =>
      ⟨⟨x, hx⟩, Subtype.ext hxz⟩⟩).toHomeomorphOfContinuousOpen hπc hπo
  have hKc : IsCompact (L ⁻¹' {t}) := isCompact_iff_compactSpace.2 h.symm.compactSpace
  -- and cuts off a part in a compact set
  obtain ⟨B, hB, -, hside⟩ := subset_isCompact_or e hKc (isOpen_lt hL continuous_const :
    IsOpen {x | L x < t}) (isOpen_lt continuous_const hL : IsOpen {x | t < L x})
    (disjoint_left.2 fun x (h1 : L x < t) (h2 : t < L x) => h1.asymm h2)
    (fun x hx => lt_or_gt_of_ne (show L x ≠ t from hx))
  rcases hside with hs | hs
  · obtain ⟨c, hc'⟩ := (hB.image hL).bddBelow
    obtain ⟨k, hk⟩ := exists_int_lt (min c t - t)
    obtain ⟨x, hx⟩ := hlev k
    have hlt : L x < t := by linarith [min_le_right c t]
    linarith [hc' (mem_image_of_mem L (hs hlt)), min_le_left c t]
  · obtain ⟨c, hc'⟩ := (hB.image hL).bddAbove
    obtain ⟨k, hk⟩ := exists_int_gt (max c t - t)
    obtain ⟨x, hx⟩ := hlev k
    have hlt : t < L x := by linarith [le_max_right c t]
    linarith [hc' (mem_image_of_mem L (hs hlt)), le_max_left c t]

end IsCoveringMap

namespace Circle

variable {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

/-- **The cover of a forward map is a product.**  On a simply connected cover a level of the lift
of a map that turns forward everywhere times the line is the whole space, by the lifted flow. -/
theorem exists_homeomorph_prod_liftedLevel {f : C(W, Circle)}
    (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ)) {v : (x : W) → TangentSpace (𝓡∂ n) x}
    (hv : ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ n) W)))
    (htan : ∀ x, (𝓡∂ n).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin n)) (v x) 0 = 0)
    (hfv : ∀ x, 0 < angularSpeed (𝓡∂ n) f x (v x))
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → W} (hp : IsCoveringMap p) (u : C(X, ℝ))
    (hu : ∀ x, Circle.exp (2 * π * u x) = f (p x)) (t : ℝ) :
    ConnectedSpace ↥(u ⁻¹' {t}) ∧ Nonempty (X ≃ₜ ↥(u ⁻¹' {t}) × ℝ) := by
  refine ⟨isConnected_iff_connectedSpace.1
    (isSimplyConnected_liftedLevel hf hv htan hfv hp u hu t).isPathConnected.isConnected, ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_flow_hit hf hv htan hfv hp u hu
  obtain ⟨η, hη⟩ := hΦ t
  have hback : ∀ (k : ↥(u ⁻¹' {t})) (s : ℝ), η (Φ (-s) k) = s := fun k s =>
    ((hη _).2 s (by rw [← Φ.map_add, add_neg_cancel, Φ.map_zero_apply]; exact k.2)).symm
  exact ⟨{ toFun := fun x => (⟨Φ (η x) x, (hη x).1⟩, η x)
           invFun := fun q => Φ (-q.2) q.1
           left_inv := fun x => by
             show Φ (-η x) (Φ (η x) x) = x
             rw [← Φ.map_add, neg_add_cancel, Φ.map_zero_apply]
           right_inv := fun q => by
             refine Prod.ext (Subtype.ext ?_) (hback q.1 q.2)
             show Φ (η (Φ (-q.2) q.1)) (Φ (-q.2) q.1) = q.1
             rw [hback, ← Φ.map_add, add_neg_cancel, Φ.map_zero_apply]
           continuous_toFun :=
             ((Φ.continuous η.continuous continuous_id).subtype_mk _).prodMk η.continuous
           continuous_invFun :=
             Φ.continuous continuous_snd.neg (continuous_subtype_val.comp continuous_fst) }⟩

end Circle

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **Retracting levels make the class fibred.**  Let a smooth map inducing a class on a compact
oriented irreducible 3-manifold be regular, boundary included, at the ends of an arc and a product
over the other arc.  If the universal cover is a connected non-compact space times the line, the
levels of the lifted map over both ends retract, and the part of the boundary over the arc is made
of annuli with one circle over each end, then the class fibers over the circle. -/
theorem fibersOverCircle_of_band_cover (o : Manifold.Orientation (𝓡∂ 3) N) (hN : IsIrreducible N)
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
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] {π' : X → N}
    (hπ : IsCoveringMap π') (hsurj : Surjective π') (L : C(X, ℝ))
    (hL : ∀ x, Circle.exp (2 * π * L x) = F (π' x))
    (ha : ∀ m : ℤ, (L ⁻¹' {a + m}).IsRetractOf univ)
    (hbr : ∀ m : ℤ, (L ⁻¹' {b + m}).IsRetractOf univ)
    {P : Type*} [TopologicalSpace P] [ConnectedSpace P] [NoncompactSpace P] (e : X ≃ₜ P × ℝ)
    (hΦ : ∀ y ∈ (𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b),
      ∃ Φ : Circle × I ≃ₜ ↥(connectedComponentIn
          ((𝓡∂ 3).boundary N ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y),
        (∀ p, F (Φ p) = Circle.exp (2 * π * a) ↔ p.2 = 0) ∧
        ∀ p, F (Φ p) = Circle.exp (2 * π * b) ↔ p.2 = 1) :
    FibersOverCircle φ := by
  obtain ⟨side, hsi, hsr, hs0, hs1⟩ :=
    Circle.exists_side_of_annuli hF hab (hreg a (.inl rfl)) hΦ
  have hband := fun y (hy : y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) =>
    hπ.exists_band_eq_connectedComponentIn L.continuous hL hab.le hb ha hbr hsurj hy
  choose m hm using hband
  refine fibersOverCircle_of_band_ends o hN F hF hφ hab hb hreg h hh hU side hsi hsr hs0 hs1
    (fun y hy c hc => ?_) (fun y hy c hc => ?_) (fun y hy c hc => ?_) (fun y hy => ?_)
  · rw [(hm y hy c hc).2.1]
    exact (hm y hy c hc).2.2
  · have hsub : π' '' (L ⁻¹' {c + (m y hy : ℝ)}) ⊆
        π' '' (L ⁻¹' Icc (a + (m y hy : ℝ)) (b + (m y hy : ℝ))) :=
      image_mono fun x (hx : L x = c + (m y hy : ℝ)) => show L x ∈ Icc _ _ by
        rw [hx]; rcases hc with rfl | rfl <;> constructor <;> linarith
    exact bijective_map_inclusion_congr (hm y hy c hc).2.1 (hm y hy c hc).1 (h' := hsub)
      (hπ.bijective_map_inclusion_band L.continuous hL hab.le hb ha hbr (m y hy) hc hsub)
  · refine injective_map_val_congr (hm y hy c hc).2.1
      (hπ.injective_map_val_level L.continuous hL ?_)
    rcases hc with rfl | rfl
    exacts [ha _, hbr _]
  · rw [(hm y hy a (.inl rfl)).2.1]
    have hcl : IsClosed (π' '' (L ⁻¹' {a + (m y hy : ℝ)})) := by
      rw [← (hm y hy a (.inl rfl)).2.1]
      exact (Circle.isClosed_component hy).inter (isClosed_singleton.preimage F.continuous)
    refine hπ.nontrivial_fundamentalGroup_image_level L.continuous hL e (ha _) (fun k => ?_)
      hcl.isCompact
    obtain ⟨x, hx⟩ := (ha (m y hy + k)).isSimplyConnected.nonempty
    exact ⟨x, (show L x = a + ((m y hy + k : ℤ) : ℝ) from hx).trans (by push_cast; ring)⟩

end Manifold3
