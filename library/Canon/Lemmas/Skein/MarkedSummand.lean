/-
Links of a marked surface over a summand of the surface.
-/
import Canon.Skein.MarkedLinkMonoid
import Canon.Skein.MarkedSkein
import Canon.Lemmas.Skein.MarkedLinkMap
import Canon.Lemmas.Skein.TangleDisjointSum

/-!
# Links of a marked surface over a summand

Let `j : S₁ → S` be the inclusion of a summand of an oriented surface with the retraction `r`
(`Skein.IsSummand`) and `B` a set of marked points of `S`.  A link of `(S₁, j ⁻¹' B)` is carried
to a link of `(S, B)`, and the points of a link of `(S, B)` over the summand form a link of
`(S₁, j ⁻¹' B)`: a band is connected.  Both operations respect isotopy and the skein relations;
for two complementary summands a link is the union of its parts, and such a union is isotopic to
the stack of the two parts in either order.

## Main definitions and statements

* `Skein.MarkedLink.extend`, `Skein.MarkedLink.part`: the two operations.
* `Skein.MarkedLink.IsSkeinTriple.part_cases`, `Skein.MarkedLink.IsTrivialUnion.part_cases`,
  `Skein.MarkedLink.HasBoundaryParallelArc.part_cases`: a skein relation and an arc parallel to
  the boundary lie over one of two complementary summands.
* `Skein.MarkedLink.isotopicB_stack_of_disjoint`: stacking links over disjoint sets of the
  surface gives a link isotopic to their union.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S} {j : S₁ → S} {r : S → S₁}
  {B : Set S}

namespace IsSummand

/-- The inclusion of a summand has injective differentials. -/
theorem injective_mfderiv (h : IsSummand o₁ o j r) (x : S₁) :
    Injective (mfderiv I I j x) := by
  have hcomp : mfderiv I I (r ∘ j) x = (mfderiv I I r (j x)).comp (mfderiv I I j x) :=
    mfderiv_comp x (h.contMDiff_retraction.mdifferentiableAt (by simp))
      (h.contMDiff.mdifferentiableAt (by simp))
  rw [show r ∘ j = id from funext h.leftInverse, mfderiv_id] at hcomp
  intro v w hvw
  have h1 := DFunLike.congr_fun hcomp v
  have h2 := DFunLike.congr_fun hcomp w
  exact h1.trans ((congrArg (mfderiv I I r (j x)) hvw).trans h2.symm)

/-- The boundary points of a summand are the points sent to boundary points. -/
theorem apply_mem_boundary_iff (h : IsSummand o₁ o j r) (x : S₁) :
    j x ∈ I.boundary S ↔ x ∈ I.boundary S₁ :=
  (TangleStack.mem_boundary_prod_real_iff (p := (j x, (0 : ℝ)))).symm.trans
    ((h.prodMap_mem_boundary_iff (p := (x, (0 : ℝ)))).trans
      TangleStack.mem_boundary_prod_real_iff)

variable {n m k k' : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {e : Fin k → Fin n} {e' : Fin k' → Fin m}

/-- An untwisted band over a summand is untwisted in the summand. -/
theorem isUntwistedBand_corestrict (h : IsSummand o₁ o j r) {g : ℝ × ℝ → S × ℝ}
    (hg : IsUntwistedBand I g) (hmem : ∀ p ∈ bandRect, g p ∈ range (Prod.map j (id : ℝ → ℝ))) :
    IsUntwistedBand I (Prod.map r (id : ℝ → ℝ) ∘ g) := by
  obtain ⟨G, hG, hsys, hends, hzero, hflat⟩ := hg
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, zero_le_one⟩⟩
  -- the whole deformation stays over the summand
  have hall : ∀ u, ∀ p ∈ bandRect, G u 0 p ∈ range (Prod.map j (id : ℝ → ℝ)) := by
    obtain ⟨k, e, -, hm, hs⟩ := exists_enumeration_of_isClopen_on
      (g := fun (i : Fin 1) (q : ℝ × ℝ × ℝ) => G q.1 i q.2)
      (isPreconnected_univ.prod isPreconnected_bandRect) (fun i => (hG.2 i).continuousOn)
      h.isClopen_range_prodMap
    obtain ⟨l, hl⟩ := hs 0 (0, 0, 0) ⟨mem_univ _, h00⟩ (by
      simp only [hzero _ h00]
      exact hmem _ h00)
    exact fun u p hp => hl ▸ hm l (u, p) ⟨mem_univ u, hp⟩
  have hempty : ∀ f : Fin 0 → ℝ × ℝ → S₁ × ℝ, f = Fin.elim0 := fun f => funext fun i => i.elim0
  refine ⟨fun u i => Prod.map r (id : ℝ → ℝ) ∘ G u i,
    ⟨fun i => i.elim0, fun i => h.contMDiff_retraction_prodMap.comp_contMDiffOn (hG.2 i)⟩,
    fun u hu => ?_, fun u hu p hp hp' => congrArg (Prod.map r id) (hends u hu p hp hp'),
    fun p hp => congrArg (Prod.map r id) (hzero p hp), fun p hp => ?_⟩
  · have h1 := h.isBandSystem_corestrict (hsys u hu) (e := id) (e' := id) injective_id
      injective_id (fun i => i.elim0) fun i p hp => by
        rw [Fin.fin_one_eq_zero (id i)]
        exact hall u p hp
    rwa [hempty fun i => Prod.map r (id : ℝ → ℝ) ∘ (Fin.elim0 : Fin 0 → ℝ × ℝ → S × ℝ) (id i)]
      at h1
  · have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q => r (G 1 0 q).1) bandRect :=
      h.contMDiff_retraction.comp_contMDiffOn
        (contMDiff_fst.comp_contMDiffOn ((hsys 1 ⟨zero_le_one, le_rfl⟩).2.1 0))
    have heq : ∀ q ∈ bandRect, (j ∘ fun q => r (G 1 0 q).1) q = (G 1 0 q).1 := fun q hq =>
      congrArg Prod.fst (h.prodMap_retraction (hall 1 q hq))
    have h2 := hflat p hp
    rw [← mfderivWithin_congr heq (heq p hp),
      mfderiv_comp_mfderivWithin p (h.contMDiff.mdifferentiableAt (by simp))
        ((hsm.mdifferentiableOn (by simp)) p hp) (TangleStack.uniqueMDiffOn_bandRect p hp)] at h2
    exact Injective.of_comp h2

/-- The bands of a parametrised link which lie over a summand parametrise a link of it. -/
theorem isMarkedLinkParam_corestrict (h : IsSummand o₁ o j r)
    (hc : IsMarkedLinkParam I B c a) (he : Injective e) (he' : Injective e')
    (hmem : ∀ i p, c (e i) p ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hmem' : ∀ i, ∀ p ∈ bandRect, a (e' i) p ∈ range (Prod.map j (id : ℝ → ℝ))) :
    IsMarkedLinkParam I (j ⁻¹' B) (fun i => Prod.map r (id : ℝ → ℝ) ∘ c (e i))
      (fun i => Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨h.isBandSystem_corestrict h1 he he' hmem hmem',
    fun i p hp q hq hpq ht => h2 (e' i) p hp q hq hpq ht, fun i t ht => ?_,
    fun i => h.isUntwistedBand_corestrict (h4 (e' i)) (hmem' i)⟩
  have hkey : ∀ p ∈ bandRect,
      ((Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) p).1 ∈ j ⁻¹' B ↔ (a (e' i) p).1 ∈ B := fun p hp => by
    rw [mem_preimage, comp_apply, show j (Prod.map r (id : ℝ → ℝ) (a (e' i) p)).1 = (a (e' i) p).1
      from congrArg Prod.fst (h.prodMap_retraction (hmem' i p hp))]
  obtain ⟨p, hp, huniq⟩ := h3 (e' i) t ht
  exact ⟨p, ⟨hp.1, hp.2.1, (hkey p hp.1).2 hp.2.2⟩,
    fun q hq => huniq q ⟨hq.1, hq.2.1, (hkey q hq.1).1 hq.2.2⟩⟩

end IsSummand

namespace MarkedLink

/-- A link of a summand as a link of the whole surface. -/
def extend (h : IsSummand o₁ o j r) (L : MarkedLink I (j ⁻¹' B)) : MarkedLink I B :=
  ⟨Prod.map j (id : ℝ → ℝ) '' L.1, L.2.map h.contMDiff h.injective h.injective_mfderiv
    h.apply_mem_boundary_iff fun _ => Iff.rfl⟩

/-- The points of the extension of a link of a summand. -/
theorem coe_extend (h : IsSummand o₁ o j r) (L : MarkedLink I (j ⁻¹' B)) :
    (L.extend h).1 = Prod.map j (id : ℝ → ℝ) '' L.1 :=
  rfl

/-- The part of a link of a marked surface over a summand. -/
def part (h : IsSummand o₁ o j r) (L : MarkedLink I B) : MarkedLink I (j ⁻¹' B) :=
  ⟨Prod.map j (id : ℝ → ℝ) ⁻¹' L.1, by
    obtain ⟨n, m, c, a, hc, hL⟩ := L.2
    obtain ⟨k, k', e, e', he, he', hmem, hmem', hsurj, hsurj'⟩ :=
      hc.1.exists_enumerations h.isClopen_range_prodMap
    refine ⟨k, k', _, _, h.isMarkedLinkParam_corestrict hc he he' hmem hmem', ?_⟩
    rw [hL, h.bandSystemSet_corestrict hmem hmem' hsurj hsurj']⟩

/-- The points of the part of a link over a summand. -/
theorem coe_part (h : IsSummand o₁ o j r) (L : MarkedLink I B) :
    (L.part h).1 = Prod.map j (id : ℝ → ℝ) ⁻¹' L.1 :=
  rfl

/-- Extension respects isotopy. -/
theorem IsotopicB.extend (h : IsSummand o₁ o j r) {L L' : MarkedLink I (j ⁻¹' B)}
    (hL : L.IsotopicB L') : (L.extend h).IsotopicB (L'.extend h) := by
  obtain ⟨n, m, c, a, hs, hP, h0, h1⟩ := hL
  have hJ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    h.contMDiff.prodMap contMDiff_id
  refine ⟨n, m, fun u i => Prod.map j (id : ℝ → ℝ) ∘ c u i,
    fun u i => Prod.map j (id : ℝ → ℝ) ∘ a u i,
    ⟨fun i => hJ.comp (hs.1 i), fun i => hJ.comp_contMDiffOn (hs.2 i)⟩,
    fun u hu => (hP u hu).map h.contMDiff h.injective h.injective_mfderiv
      h.apply_mem_boundary_iff fun _ => Iff.rfl, ?_, ?_⟩
  · rw [coe_extend, h0, TangleStack.bandSystemSet_comp]
  · rw [coe_extend, h1, TangleStack.bandSystemSet_comp]

/-- Isotopic links have isotopic parts over a summand. -/
theorem IsotopicB.part (h : IsSummand o₁ o j r) {L L' : MarkedLink I B} (hL : L.IsotopicB L') :
    (L.part h).IsotopicB (L'.part h) := by
  obtain ⟨n, m, c, a, hsm, hpar, h0, h1⟩ := hL
  obtain ⟨k, e, he, hmem, hsurj⟩ := exists_enumeration_of_isClopen
    (g := fun (i : Fin n) (q : ℝ × ℝ × ℝ) => c q.1 i q.2) (fun i => (hsm.1 i).continuous)
    h.isClopen_range_prodMap
  obtain ⟨k', e', he', hmem', hsurj'⟩ := exists_enumeration_of_isClopen_on
    (g := fun (i : Fin m) (q : ℝ × ℝ × ℝ) => a q.1 i q.2)
    (isPreconnected_univ.prod isPreconnected_bandRect) (fun i => (hsm.2 i).continuousOn)
    h.isClopen_range_prodMap
  have hm : ∀ u i p, c u (e i) p ∈ range (Prod.map j (id : ℝ → ℝ)) := fun u i p => hmem i (u, p)
  have hm' : ∀ u i, ∀ p ∈ bandRect, a u (e' i) p ∈ range (Prod.map j (id : ℝ → ℝ)) :=
    fun u i p hp => hmem' i (u, p) ⟨mem_univ u, hp⟩
  refine ⟨k, k', fun u i => Prod.map r (id : ℝ → ℝ) ∘ c u (e i),
    fun u i => Prod.map r (id : ℝ → ℝ) ∘ a u (e' i),
    ⟨fun i => h.contMDiff_retraction_prodMap.comp (hsm.1 (e i)),
      fun i => h.contMDiff_retraction_prodMap.comp_contMDiffOn (hsm.2 (e' i))⟩,
    fun u hu => h.isMarkedLinkParam_corestrict (hpar u hu) he he' (hm u) (hm' u), ?_, ?_⟩
  · rw [coe_part, h0]
    exact (h.bandSystemSet_corestrict (hm 0) (hm' 0) (fun i p => hsurj i (0, p))
      fun i p hp => hsurj' i (0, p) ⟨mem_univ _, hp⟩).symm
  · rw [coe_part, h1]
    exact (h.bandSystemSet_corestrict (hm 1) (hm' 1) (fun i p => hsurj i (1, p))
      fun i p hp => hsurj' i (1, p) ⟨mem_univ _, hp⟩).symm

omit [IsManifold I ∞ S] in
/-- The stack of two links over disjoint sets of the surface, in either order, is isotopic to
their union: the heights are moved back linearly. -/
theorem isotopicB_stack_of_disjoint {L L' U : MarkedLink I B}
    (hd : ∀ p ∈ L.1, ∀ q ∈ L'.1, p.1 ≠ q.1) (hU : U.1 = L.1 ∪ L'.1) :
    (L.stack L').IsotopicB U := by
  obtain ⟨n, m, c, a, hP, e⟩ := L.2
  obtain ⟨n', m', c', a', hP', e'⟩ := L'.2
  refine ⟨n' + n, m' + m,
    fun u => Fin.append (fun i => Prod.map id (Height.unitUp u) ∘ c' i)
      (fun i => Prod.map id (Height.unitDown u) ∘ c i),
    fun u => Fin.append (fun i => Prod.map id (Height.unitUp u) ∘ a' i)
      (fun i => Prod.map id (Height.unitDown u) ∘ a i),
    TangleStack.isSmoothBandDeformation_append
      (TangleStack.isSmoothBandDeformation_push (TangleStack.isSmoothBandDeformation_const hP'.1)
        Height.contDiff_unitUp)
      (TangleStack.isSmoothBandDeformation_push (TangleStack.isSmoothBandDeformation_const hP.1)
        Height.contDiff_unitDown),
    fun u _ => (hP'.prodMap_id (Height.contDiff_mix_apply Height.contDiff_up contDiff_id u)
      (Height.deriv_unitUp_pos u)).append
      (hP.prodMap_id (Height.contDiff_mix_apply Height.contDiff_down contDiff_id u)
        (Height.deriv_unitDown_pos u)) ?_, ?_, ?_⟩
  · rw [TangleStack.bandSystemSet_comp, TangleStack.bandSystemSet_comp, ← e, ← e', disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, hpq⟩
    exact hd p hp q hq (congrArg Prod.fst hpq :)
  · show Prod.map id Height.up '' L'.1 ∪ Prod.map id Height.down '' L.1 = _
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, ← e, ← e', funext Height.unitUp_zero,
      funext Height.unitDown_zero]
  · rw [hU, TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, ← e, ← e', (funext Height.unitUp_one :
      Height.unitUp 1 = id), (funext Height.unitDown_one : Height.unitDown 1 = id), Prod.map_id,
      image_id, image_id, union_comm]

variable [FiniteDimensional ℝ E]

/-- Extension carries a skein triple to a skein triple. -/
theorem IsSkeinTriple.extend (h : IsSummand o₁ o j r) {Lp L0 Li : MarkedLink I (j ⁻¹' B)}
    (hT : IsSkeinTriple o₁ Lp L0 Li) :
    IsSkeinTriple o (Lp.extend h) (L0.extend h) (Li.extend h) := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hP, hL, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := hT
  have hJ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map j (id : ℝ → ℝ)) :=
    h.contMDiff.prodMap contMDiff_id
  have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsCrossStrip c φ σ →
      IsCrossStrip (fun i => Prod.map j (id : ℝ → ℝ) ∘ c i) (Prod.map j (id : ℝ → ℝ) ∘ φ) σ := by
    rintro σ ⟨i, t₀, v, ε, hv, hε, hs⟩
    exact ⟨i, t₀, v, ε, hv, hε, fun t ht s hs' => congrArg _ (hs t ht s hs')⟩
  have harc : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), IsArcCrossStrip a φ σ →
      IsArcCrossStrip (fun i => Prod.map j (id : ℝ → ℝ) ∘ a i)
        (Prod.map j (id : ℝ → ℝ) ∘ φ) σ := by
    rintro σ ⟨i, t₀, v, ε, hv, hε, hs⟩
    exact ⟨i, t₀, v, ε, hv, hε, fun t ht s hs' =>
      ⟨(hs t ht s hs').1, (hs t ht s hs').2.1, congrArg _ (hs t ht s hs').2.2⟩⟩
  refine ⟨_, hφ.comp hJ h.injective_prodMap (h.isMarkedEmbedding univ).preserves_prodMap,
    ⟨n, m, _, _, hP.map h.contMDiff h.injective h.injective_mfderiv h.apply_mem_boundary_iff
      fun _ => Iff.rfl, by rw [coe_extend, hL, TangleStack.bandSystemSet_comp],
      hover.imp (hstrip _) (harc _), hunder.imp (hstrip _) (harc _)⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [coe_extend, image_comp, ← image_inter h.injective_prodMap,
      ← image_sdiff h.injective_prodMap, e1, e2, e3, e4]
  exact congrArg _ (e4.symm.trans e5)

/-- Extension carries a union with a trivial knot to such a union. -/
theorem IsTrivialUnion.extend (h : IsSummand o₁ o j r) {L L' : MarkedLink I (j ⁻¹' B)}
    (hT : IsTrivialUnion o₁ L L') : IsTrivialUnion o (L.extend h) (L'.extend h) := by
  obtain ⟨φ, hφ, hd, hL'⟩ := hT
  refine ⟨_, hφ.comp (h.contMDiff.prodMap contMDiff_id) h.injective_prodMap
    (h.isMarkedEmbedding univ).preserves_prodMap, ?_, ?_⟩
  · rw [coe_extend, image_comp]
    exact (disjoint_image_iff h.injective_prodMap).2 hd
  · rw [coe_extend, coe_extend, hL', image_union, image_comp]

/-- A skein triple around a ball over a summand gives a skein triple of the parts. -/
theorem _root_.Skein.IsSummand.isSkeinTriple_markedPart (h : IsSummand o₁ o j r)
    {Lp L0 Li : MarkedLink I B}
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (h0 : φ 0 ∈ range (Prod.map j (id : ℝ → ℝ)))
    (hT : (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
        IsMarkedLinkParam I B c a ∧ Lp.1 = bandSystemSet c a ∧
        (IsCrossStrip c φ overStrip ∨ IsArcCrossStrip a φ overStrip) ∧
        (IsCrossStrip c φ underStrip ∨ IsArcCrossStrip a φ underStrip)) ∧
      Lp.1 ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) ∧
      L0.1 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) ∧
      Li.1 ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) ∧
      Lp.1 \ φ '' standardBall = L0.1 \ φ '' standardBall ∧
      Lp.1 \ φ '' standardBall = Li.1 \ φ '' standardBall) :
    IsSkeinTriple o₁ (Lp.part h) (L0.part h) (Li.part h) := by
  obtain ⟨φ₁, hφ₁, rfl⟩ := h.exists_isOrientedBall hφ h0
  obtain ⟨⟨n, m, c, a, hc, hTp, hover, hunder⟩, e1, e2, e3, e4, e5⟩ := hT
  obtain ⟨k, k', e, e', hinj, hinj', hmem, hmem', hsurj, hsurj'⟩ :=
    hc.1.exists_enumerations h.isClopen_range_prodMap
  have himage : ∀ B : Set (EuclideanSpace ℝ (Fin 3)),
      Prod.map j (id : ℝ → ℝ) ⁻¹' ((Prod.map j (id : ℝ → ℝ) ∘ φ₁) '' B) = φ₁ '' B := fun B => by
    rw [image_comp, preimage_image_eq _ h.injective_prodMap]
  have hcross : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsCrossStrip c (Prod.map j (id : ℝ → ℝ) ∘ φ₁) σ →
        IsCrossStrip (fun i => Prod.map r (id : ℝ → ℝ) ∘ c (e i)) φ₁ σ := by
    rintro σ ⟨i, t₀, v, ε, hv, hε, hs⟩
    obtain ⟨l, rfl⟩ := hsurj i (t₀ + v * 0, ε * 0) ⟨φ₁ (σ (0, 0)),
      (hs 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩).symm⟩
    refine ⟨l, t₀, v, ε, hv, hε, fun t ht s' hs' => ?_⟩
    change Prod.map r (id : ℝ → ℝ) (c (e l) (t₀ + v * t, ε * s')) = φ₁ (σ (t, s'))
    rw [hs t ht s' hs']
    exact h.retraction_prodMap _
  have harc : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsArcCrossStrip a (Prod.map j (id : ℝ → ℝ) ∘ φ₁) σ →
        IsArcCrossStrip (fun i => Prod.map r (id : ℝ → ℝ) ∘ a (e' i)) φ₁ σ := by
    rintro σ ⟨i, t₀, v, ε, hv, hε, hs⟩
    have hs0 := hs 0 ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩
    obtain ⟨l, rfl⟩ := hsurj' i (t₀ + v * 0, ε * 0)
      ⟨⟨hs0.1, hs0.2.1⟩, by rw [mul_zero]; exact ⟨by norm_num, by norm_num⟩⟩
      ⟨φ₁ (σ (0, 0)), hs0.2.2.symm⟩
    refine ⟨l, t₀, v, ε, hv, hε,
      fun t ht s' hs' => ⟨(hs t ht s' hs').1, (hs t ht s' hs').2.1, ?_⟩⟩
    change Prod.map r (id : ℝ → ℝ) (a (e' l) (t₀ + v * t, ε * s')) = φ₁ (σ (t, s'))
    rw [(hs t ht s' hs').2.2]
    exact h.retraction_prodMap _
  refine ⟨φ₁, hφ₁, ⟨k, k', _, _, h.isMarkedLinkParam_corestrict hc hinj hinj' hmem hmem', ?_,
    hover.imp (hcross _) (harc _), hunder.imp (hcross _) (harc _)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coe_part, hTp, h.bandSystemSet_corestrict hmem hmem' hsurj hsurj']
  · rw [coe_part, ← himage standardBall, ← preimage_inter, e1, himage]
  · rw [coe_part, ← himage standardBall, ← preimage_inter, e2, himage]
  · rw [coe_part, ← himage standardBall, ← preimage_inter, e3, himage]
  · rw [coe_part, coe_part, ← himage standardBall, ← preimage_sdiff, ← preimage_sdiff, e4]
  · rw [coe_part, coe_part, ← himage standardBall, ← preimage_sdiff, ← preimage_sdiff, e5]

section Complementary

variable {S₂ : Type*} [TopologicalSpace S₂] [ChartedSpace H S₂] [IsManifold I ∞ S₂]
  {o₂ : Manifold.Orientation I S₂} {j₂ : S₂ → S} {r₂ : S → S₂}

/-- A skein triple lies over one of two complementary summands. -/
theorem IsSkeinTriple.part_cases (h₁ : IsSummand o₁ o j r) (h₂ : IsSummand o₂ o j₂ r₂)
    (hcompl : IsCompl (range j) (range j₂)) {Lp L0 Li : MarkedLink I B}
    (hT : IsSkeinTriple o Lp L0 Li) :
    (IsSkeinTriple o₁ (Lp.part h₁) (L0.part h₁) (Li.part h₁) ∧ L0.part h₂ = Lp.part h₂ ∧
        Li.part h₂ = Lp.part h₂) ∨
      (IsSkeinTriple o₂ (Lp.part h₂) (L0.part h₂) (Li.part h₂) ∧ L0.part h₁ = Lp.part h₁ ∧
        Li.part h₁ = Lp.part h₁) := by
  obtain ⟨φ, hφ, hdata⟩ := hT
  have hball : φ '' standardBall ⊆ range φ := image_subset_range _ _
  rcases mem_range_prodMap_or_of_isCompl hcompl (φ 0) with ⟨h0, h0'⟩ | ⟨h0, h0'⟩
  · have hd := (h₂.disjoint_range_of_notMem hφ.1.continuous h0').mono_left hball
    exact Or.inl ⟨h₁.isSkeinTriple_markedPart hφ h0 hdata,
      Subtype.ext (preimage_eq_of_diff_eq hdata.2.2.2.2.1 hd).symm,
      Subtype.ext (preimage_eq_of_diff_eq hdata.2.2.2.2.2 hd).symm⟩
  · have hd := (h₁.disjoint_range_of_notMem hφ.1.continuous h0').mono_left hball
    exact Or.inr ⟨h₂.isSkeinTriple_markedPart hφ h0 hdata,
      Subtype.ext (preimage_eq_of_diff_eq hdata.2.2.2.2.1 hd).symm,
      Subtype.ext (preimage_eq_of_diff_eq hdata.2.2.2.2.2 hd).symm⟩

/-- A union with a trivial knot lies over one of two complementary summands. -/
theorem IsTrivialUnion.part_cases (h₁ : IsSummand o₁ o j r) (h₂ : IsSummand o₂ o j₂ r₂)
    (hcompl : IsCompl (range j) (range j₂)) {L L' : MarkedLink I B}
    (hT : IsTrivialUnion o L L') :
    (IsTrivialUnion o₁ (L.part h₁) (L'.part h₁) ∧ L'.part h₂ = L.part h₂) ∨
      (IsTrivialUnion o₂ (L.part h₂) (L'.part h₂) ∧ L'.part h₁ = L.part h₁) := by
  obtain ⟨φ, hφ, hd, hL'⟩ := hT
  have hann : φ '' standardAnnulus ⊆ range φ := image_subset_range _ _
  have hdiff : L'.1 \ φ '' standardAnnulus = L.1 \ φ '' standardAnnulus := by
    rw [hL', union_sdiff_right]
  rcases mem_range_prodMap_or_of_isCompl hcompl (φ 0) with ⟨h0, h0'⟩ | ⟨h0, h0'⟩
  · have hoff := (h₂.disjoint_range_of_notMem hφ.1.continuous h0').mono_left hann
    obtain ⟨φ₁, hφ₁, rfl⟩ := h₁.exists_isOrientedBall hφ h0
    refine Or.inl ⟨⟨φ₁, hφ₁, ?_, ?_⟩, Subtype.ext (preimage_eq_of_diff_eq hdiff hoff)⟩
    · rw [coe_part, ← preimage_image_eq (φ₁ '' standardBall) h₁.injective_prodMap, ← image_comp]
      exact hd.preimage _
    · rw [coe_part, coe_part, hL', preimage_union, image_comp,
        preimage_image_eq _ h₁.injective_prodMap]
  · have hoff := (h₁.disjoint_range_of_notMem hφ.1.continuous h0').mono_left hann
    obtain ⟨φ₂, hφ₂, rfl⟩ := h₂.exists_isOrientedBall hφ h0
    refine Or.inr ⟨⟨φ₂, hφ₂, ?_, ?_⟩, Subtype.ext (preimage_eq_of_diff_eq hdiff hoff)⟩
    · rw [coe_part, ← preimage_image_eq (φ₂ '' standardBall) h₂.injective_prodMap, ← image_comp]
      exact hd.preimage _
    · rw [coe_part, coe_part, hL', preimage_union, image_comp,
        preimage_image_eq _ h₂.injective_prodMap]

omit [FiniteDimensional ℝ E] in
/-- An arc parallel to the boundary which starts over a summand gives one in the part. -/
theorem _root_.Skein.IsSummand.hasBoundaryParallelArc_markedPart (h : IsSummand o₁ o j r)
    {L : MarkedLink I B} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hP : IsMarkedLinkParam I B c a) (hL : L.1 = bandSystemSet c a) {i : Fin m} {ε : ℝ}
    {g : ℝ × ℝ → S × ℝ} (hε : |ε| = 1) (hg1 : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1))
    (hg2 : InjOn g (Icc 0 1 ×ˢ Icc 0 1)) (hg3 : ∀ t ∈ Icc (0 : ℝ) 1, g (t, 0) = a i (t, ε))
    (hg4 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 1 →
      g p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ))
    (hg5 : g '' (Icc 0 1 ×ˢ Icc 0 1) ∩ L.1 = a i '' (Icc 0 1 ×ˢ {ε}))
    (h0 : a i (0, ε) ∈ range (Prod.map j (id : ℝ → ℝ))) :
    (L.part h).HasBoundaryParallelArc := by
  obtain ⟨k, k', e, e', hinj, hinj', hmem, hmem', hsurj, hsurj'⟩ :=
    hP.1.exists_enumerations h.isClopen_range_prodMap
  have hsub : Icc (0 : ℝ) 1 ×ˢ {ε} ⊆ bandRect := fun p hp =>
    ⟨hp.1, by rw [mem_singleton_iff.1 hp.2]; exact abs_le.1 hε.le⟩
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  obtain ⟨l, rfl⟩ := hsurj' i _ (hsub (mk_mem_prod ⟨le_rfl, zero_le_one⟩ (mem_singleton ε))) h0
  have hsq : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g p ∈ range (Prod.map j (id : ℝ → ℝ)) :=
    fun p hp => ((isPreconnected_Icc.prod isPreconnected_Icc).image g hg1).subset_isClopen
      h.isClopen_range_prodMap
      ⟨g (0, 0), mem_image_of_mem g h00, by rw [hg3 0 ⟨le_rfl, zero_le_one⟩]; exact h0⟩
      (mem_image_of_mem g hp)
  refine ⟨k, k', _, _, h.isMarkedLinkParam_corestrict hP hinj hinj' hmem hmem', ?_, l, ε,
    Prod.map r (id : ℝ → ℝ) ∘ g, hε,
    h.contMDiff_retraction_prodMap.continuous.comp_continuousOn hg1, fun p hp q hq hpq => ?_,
    fun t ht => congrArg (Prod.map r id) (hg3 t ht), fun p hp hp' => ?_, ?_⟩
  · rw [coe_part, hL, h.bandSystemSet_corestrict hmem hmem' hsurj hsurj']
  · have hpq' := congrArg (Prod.map j (id : ℝ → ℝ)) hpq
    simp only [comp_apply, h.prodMap_retraction (hsq p hp), h.prodMap_retraction (hsq q hq)]
      at hpq'
    exact hg2 hp hq hpq'
  · rw [comp_apply, ← h.prodMap_mem_boundary_iff, h.prodMap_retraction (hsq p hp)]
    exact hg4 p hp hp'
  · apply h.injective_prodMap.image_injective
    rw [image_inter h.injective_prodMap, coe_part, image_preimage_eq_inter_range, ← image_comp,
      ← image_comp,
      image_congr (f := Prod.map j (id : ℝ → ℝ) ∘ Prod.map r (id : ℝ → ℝ) ∘ g) (g := g)
        (fun p hp => h.prodMap_retraction (hsq p hp)),
      image_congr (f := Prod.map j (id : ℝ → ℝ) ∘ Prod.map r (id : ℝ → ℝ) ∘ a (e' l))
        (g := a (e' l)) (fun p hp => h.prodMap_retraction (hmem' l p (hsub hp))),
      ← inter_assoc, hg5, inter_eq_left]
    rintro _ ⟨p, hp, rfl⟩
    exact hmem' l p (hsub hp)

omit [FiniteDimensional ℝ E] in
/-- An arc parallel to the boundary lies over one of two complementary summands. -/
theorem HasBoundaryParallelArc.part_cases (h₁ : IsSummand o₁ o j r)
    (h₂ : IsSummand o₂ o j₂ r₂) (hcompl : IsCompl (range j) (range j₂)) {L : MarkedLink I B}
    (hL : L.HasBoundaryParallelArc) :
    (L.part h₁).HasBoundaryParallelArc ∨ (L.part h₂).HasBoundaryParallelArc := by
  obtain ⟨n, m, c, a, hP, hc, i, ε, g, hε, hg1, hg2, hg3, hg4, hg5⟩ := hL
  rcases mem_range_prodMap_or_of_isCompl hcompl (a i (0, ε)) with ⟨h0, -⟩ | ⟨h0, -⟩
  · exact Or.inl (h₁.hasBoundaryParallelArc_markedPart hP hc hε hg1 hg2 hg3 hg4 hg5 h0)
  · exact Or.inr (h₂.hasBoundaryParallelArc_markedPart hP hc hε hg1 hg2 hg3 hg4 hg5 h0)

end Complementary

end MarkedLink

end Skein
