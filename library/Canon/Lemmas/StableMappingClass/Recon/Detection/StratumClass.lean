/-
The step at a stratum, in cohomology.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Classes
import Canon.Lemmas.StableMappingClass.Recon.Detection.Contractible
import Canon.Lemmas.StableMappingClass.Recon.Detection.MultiplyCochain
import Canon.Lemmas.StableMappingClass.Recon.Detection.Purity
import Canon.Lemmas.StableMappingClass.Recon.Detection.Strata
import Canon.Lemmas.StableMappingClass.Recon.Detection.Stratum

/-!
# One stratum, in cohomology

Let the image of `π` be a linear stratum on top of an open set `W`, with an Euler class whose
multiplication is injective in degree zero.  Then the Euler class is the class of a cocycle pure
at every point of the stratum.  So a class vanishing on `W` pulls back to a multiple of the Euler
class, and it vanishes on `W` and the stratum together when this pull-back is zero and
multiplication by the Euler class is injective in the complementary degree.

Route: the points of the stratum near which the cocycle is null form an open and closed part; the
Euler class kills its indicator, so it is empty.

## Main results

* `StableMappingClass.Recon.IsLinearStratum.exists_pure_cocycle`: the cocycle.
* `StableMappingClass.Recon.exists_mul_of_stratum`: the division.
* `StableMappingClass.Recon.eq_zero_of_stratum`: the vanishing.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology DirectSum
open ModuliIntersectionData StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X P : Type u} [TopologicalSpace X] [TopologicalSpace P]

section Cochains

variable {k : ℕ}

/-- In one universe the transport of cochains is their pull-back. -/
theorem singularCochainTransport_eq_map (f : C(P, X)) (T : singularCochain X ℂ k) :
    singularCochainTransport ℂ f k T = singularCochainMap ℂ ℂ k f T :=
  funext fun σ => congrArg T (SingularSimplex.ext_toMap fun t => by
    rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap])

/-- The value of a cocycle on the image of a cycle is that of the pulled-back class. -/
theorem value_push_eq_evalCycle (f : C(P, X)) (φ : singularCocyclesB ℂ X ℂ k)
    (z : singularChain P k) (hz : singularChainBoundary P k z = 0) :
    Finsupp.linearCombination ℤ φ.1 (singularChainPush k f z) =
      evalCycle z hz
        (ComplexCohomology.pullback f (ComplexCohomology.of k (Submodule.Quotient.mk φ))) :=
  ((evalCycle_pullback f z hz _).trans (evalCycle_of_mk _ _ φ)).symm

/-- A cocycle whose class pulls back to zero along a map pulls back to one killing cycles. -/
theorem killsRelCycles_transport_of_pullback {f : C(P, X)} {φ : singularCocyclesB ℂ X ℂ k}
    (h : ComplexCohomology.pullback f (ComplexCohomology.of k (Submodule.Quotient.mk φ)) = 0) :
    KillsRelCycles univ univ (singularCochainTransport ℂ f k φ.1) := by
  intro z _ hdz
  rw [singularCochainTransport_eq_map, linearCombination_singularCochainMap_eq,
    value_push_eq_evalCycle f φ z (eq_zero_of_mem_sdiff_univ hdz), h, map_zero]

/-- A cocycle whose class restricts to zero on a set kills the cycles of the set. -/
theorem killsRelCycles_of_pullback_subtype {W : Set X} {φ : singularCocyclesB ℂ X ℂ k}
    (h : ComplexCohomology.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X))
      (ComplexCohomology.of k (Submodule.Quotient.mk φ)) = 0) :
    KillsRelCycles univ W φ.1 := by
  intro z hz hdz
  obtain ⟨d, rfl⟩ := exists_eq_push_subset hz
  have hdd : singularChainBoundary W k d = 0 := by
    have h' := boundary_mem_of_push (A := (∅ : Set X)) (C := W) (d := d)
      (singularChainsIn_mono (fun y hy => hy.2 (mem_univ y)) _ hdz)
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (S := Subtype.val ⁻¹' (∅ : Set X))
      (disjoint_left.2 fun y hy _ => hy) h' h'
  exact (value_push_eq_evalCycle _ φ d hdd).trans ((congrArg _ h).trans (map_zero _))

/-- A cocycle killing the cycles of a set has a class which restricts to zero on it. -/
theorem pullback_subtype_eq_zero {W : Set X} {φ : singularCocyclesB ℂ X ℂ k}
    (h : KillsRelCycles univ W φ.1) :
    ComplexCohomology.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X))
      (ComplexCohomology.of k (Submodule.Quotient.mk φ)) = 0 := by
  refine eq_zero_of_forall_evalCycle fun n z hz => ?_
  rcases eq_or_ne k n with rfl | hne
  · rw [← value_push_eq_evalCycle _ φ z hz]
    exact h _ (singularChainPush_mem_singularChainsIn _ _ (S := univ) (fun y _ => y.2)
      ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _))
      (boundary_mem_of_eq_zero (singularChainBoundary_push_eq_zero _ hz) _)
  · rw [evalCycle_pullback]
    exact evalCycle_of_ne _ _ hne _

/-- When near each point of a closed set in an open set the cocycles of the degrees up to `m` are
null, so is every cocycle of degree `m` on the open set. -/
theorem killsRelCycles_of_forall_isNullAt [T2Space X] {S O : Set X} {m : ℕ} (hS : IsClosed S)
    (hO : IsOpen O)
    (h : ∀ x ∈ S ∩ O, ∀ i ≤ m, (GermTarget.ofSupport S hS).IsNullAt O {x} i)
    {T : singularCochain X ℂ m} (hT : IsRelCocycleOn S O T) : KillsRelCycles S O T := by
  intro z hz hdz
  obtain ⟨L, hL, -, hzL, hmin⟩ := exists_compact_image (ContinuousMap.id X) z
  have hLO : L ⊆ O := hmin O hz
  obtain ⟨N, hN, hLN, hNO, hk⟩ := GermTarget.isNullAt_of_forall_singleton
    (D := GermTarget.ofSupport S hS) h (L ∩ S) (hL.inter_right hS)
    (fun x hx => ⟨hx.2, hLO hx.1⟩) O hO (inter_subset_left.trans hLO) Subset.rfl T ⟨rfl, hT⟩
  have hk' : KillsRelCycles S (N ∪ O \ S) T :=
    KillsRelCycles.union hS hN (hO.sdiff hS) (hT.mono (union_subset hNO sdiff_subset)) hk
      (killsRelCycles_of_isVanishingOn hT.1) fun i _ T' hT' =>
        killsRelCycles_of_isVanishingOn (hT'.1.mono fun x hx => ⟨hx, hx.2.2⟩)
  refine hk' z ((mem_singularChainsIn_iff z).2 fun σ hσ t => ?_) ?_
  · have hx := (mem_singularChainsIn_iff z).1 hzL σ hσ t
    by_cases hS' : SingularSimplex.toMap σ t ∈ S
    exacts [Or.inl (hLN ⟨hx, hS'⟩), Or.inr ⟨hLO hx, hS'⟩]
  · exact singularChainsIn_mono
      (fun x (hx : x ∈ O \ S) => (⟨Or.inr hx, hx.2⟩ : x ∈ (N ∪ O \ S) \ S)) _ hdz

end Cochains

variable {π : C(P, X)} {W : Set X} {d e : ℕ} {E : ComplexCohomology P}

namespace IsLinearStratum

/-- The open set and the stratum together are open. -/
theorem isOpen_union (hL : IsLinearStratum π W d e) (hW : IsOpen W) : IsOpen (W ∪ range π) := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  rcases hx with hx | hx
  · exact ⟨W, subset_union_left, hW, hx⟩
  · obtain ⟨c, ℓ, rfl, -, hc, -⟩ := hL.exists_chart x hx
    exact ⟨c.target, hc, c.isOpen_target, c.center_mem_target⟩

/-- The image is the part of the complement of `W` in the union. -/
theorem range_eq (hL : IsLinearStratum π W d e) : range π = Wᶜ ∩ (W ∪ range π) := by
  refine subset_antisymm (fun x hx => ⟨disjoint_left.1 hL.disjoint hx, Or.inr hx⟩) ?_
  rintro x ⟨hx, hx' | hx'⟩
  exacts [absurd hx' hx, hx']

/-- A point of the stratum has a chart in which the complement of `W` is the linear subspace. -/
theorem exists_chart_compl (hL : IsLinearStratum π W d e) {x : X} (hx : x ∈ range π) :
    ∃ (c : OrbifoldChart d X) (ℓ : (Fin d → ℂ) →L[ℂ] (Fin e → ℂ)), c.toFun 0 = x ∧
      Function.Surjective ℓ ∧ ∀ v ∈ c.source, c.toFun v ∈ Wᶜ ↔ ℓ v = 0 := by
  obtain ⟨c, ℓ, hc0, hℓ, hc, hv⟩ := hL.exists_chart x hx
  refine ⟨c, ℓ, hc0, hℓ, fun v hvs => ⟨fun h => (hv v hvs).1 ?_, fun h => ?_⟩⟩
  · exact (hc (mem_image_of_mem _ hvs)).resolve_left h
  · exact disjoint_left.1 hL.disjoint ((hv v hvs).2 h)

/-- The points of the stratum have no local cohomology. -/
theorem isAcyclicAt (hL : IsLinearStratum π W d e) {x : X} (hx : x ∈ range π) : IsAcyclicAt x := by
  obtain ⟨c, ℓ, rfl, -⟩ := hL.exists_chart_compl hx
  exact (isLocallyContractibleAt_center c).isAcyclicAt

variable [Small.{0} X]

/-- Near the stratum the cocycles of degree less than `2 e` vanishing off it are null. -/
theorem killsRelCycles_of_lt [T2Space X] (hL : IsLinearStratum π W d e) (hW : IsOpen W) {O : Set X}
    (hO : IsOpen O) (hOV : O ⊆ W ∪ range π) {k : ℕ} (hk : k < 2 * e)
    {T : singularCochain X ℂ k} (hT : IsRelCocycleOn Wᶜ O T) : KillsRelCycles Wᶜ O T := by
  refine killsRelCycles_of_forall_isNullAt hW.isClosed_compl hO
    (fun x hx i hi N hN hxN _ w hw => ?_) hT
  obtain ⟨c, ℓ, rfl, hℓ, hv⟩ := hL.exists_chart_compl
    (hL.range_eq ▸ ⟨hx.1, hOV hx.2⟩ : x ∈ range π)
  obtain ⟨N', z₀, hN', hxN', hN'N, hne, -, -⟩ :=
    exists_nhd_chain_killsRelCycles c ℓ hℓ hW.isClosed_compl hv hN (hxN rfl)
  exact ⟨N', hN', singleton_subset_iff.2 hxN', hN'N,
    hne i w (lt_of_le_of_lt hi hk).ne (hw.2.mono hN'N)⟩

/-- The cocycle of the Euler class kills the relative cycles of an open set as soon as it kills
those of the members of a cover. -/
theorem killsRelCycles_sUnion [T2Space X] (hL : IsLinearStratum π W d e) (hW : IsOpen W)
    {τ : singularCochain X ℂ (2 * e)} (hτ : IsRelCocycleOn Wᶜ univ τ) {𝒩 : Set (Set X)}
    (h𝒩 : ∀ N ∈ 𝒩, IsOpen N ∧ N ⊆ W ∪ range π ∧ KillsRelCycles Wᶜ N τ) :
    KillsRelCycles Wᶜ (⋃ N : 𝒩, (N : Set X)) τ := by
  refine killsRelCycles_iUnion_of_finset (fun N => (h𝒩 _ N.2).1) fun t => ?_
  classical
  induction t using Finset.induction_on with
  | empty => simpa using killsRelCycles_empty τ
  | @insert N t _ ih =>
    rw [Finset.set_biUnion_insert]
    have ht : IsOpen (⋃ M ∈ t, (M : Set X)) := isOpen_biUnion fun M _ => (h𝒩 _ M.2).1
    exact KillsRelCycles.union hW.isClosed_compl (h𝒩 _ N.2).1 ht (hτ.mono (subset_univ _))
      (h𝒩 _ N.2).2.2 ih fun i hi T hT => hL.killsRelCycles_of_lt hW ((h𝒩 _ N.2).1.inter ht)
        (inter_subset_left.trans (h𝒩 _ N.2).2.1) (by omega) hT

end IsLinearStratum

/-- On cochains, multiplication by a multiple of the Euler class is injective. -/
theorem killsRelCycles_of_isInjectiveMulAt {c : ℂ} (hc : c ≠ 0)
    {τ : singularCocyclesB ℂ X ℂ (2 * e)}
    (hτπ : ComplexCohomology.pullback π
      (ComplexCohomology.of (2 * e) (Submodule.Quotient.mk τ)) = c • E)
    {j : ℕ} (hinj : IsInjectiveMulAt E j) {b : singularCochain P ℂ j}
    (hb : singularCoboundary ℂ P ℂ j b = 0)
    (hk : KillsRelCycles univ univ (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * e) j (2 * e + j)
      (singularCochainTransport ℂ π (2 * e) τ.1) b)) :
    KillsRelCycles univ univ b := by
  refine killsRelCycles_of_mul_injective (singularCocycleMap ℂ ℂ (2 * e) π τ) (fun x hx => ?_) hb
    (by rwa [coe_singularCocycleMap, ← singularCochainTransport_eq_map])
  rw [← pullback_of_mk, hτπ, smul_mul_assoc, smul_eq_zero] at hx
  have h := hinj _ ⟨x, rfl⟩ (hx.resolve_left hc)
  refine DirectSum.of_injective (β := fun k => singularCohomologyB ℂ P ℂ k) j ?_
  rw [map_zero, ← DirectSum.lof_eq_of ℂ]
  exact h

/-- The locally constant cochain of an open and closed set. -/
theorem exists_indicator_cocycle {Q : Set P} (hQ : IsClopen Q) :
    ∃ f : singularCochain P ℂ 0, singularCoboundary ℂ P ℂ 0 f = 0 ∧
      IsVanishingOn f Qᶜ ∧ IsVanishingOn (f - fun _ => 1) Q := by
  classical
  refine ⟨fun σ => if SingularSimplex.toMap σ default ∈ Q then 1 else 0, funext fun σ => ?_,
    fun σ hσ => if_neg (hσ default), fun σ hσ => ?_⟩
  · have hconn : IsPreconnected (range (SingularSimplex.toMap σ)) :=
      isPreconnected_range (SingularSimplex.toMap σ).continuous
    have hiff : ∀ a b, SingularSimplex.toMap σ a ∈ Q → SingularSimplex.toMap σ b ∈ Q :=
      fun a b ha => hconn.subset_isClopen hQ ⟨_, mem_range_self a, ha⟩ (mem_range_self b)
    rw [singularCoboundary_apply, Fin.sum_univ_two]
    split_ifs with h h' h'
    · simp
    · exact absurd (hiff _ _ h) h'
    · exact absurd (hiff _ _ h') h
    · simp
  · simp only [Pi.sub_apply, if_pos (hσ default), sub_self]

namespace IsLinearStratum

variable [Small.{0} X] [T2Space X]

/-- **The cocycle of the Euler class**: it vanishes on `W`, pulls back to a non-zero multiple of
the Euler class and is pure at every point of the stratum. -/
theorem exists_pure_cocycle (hL : IsLinearStratum π W d e) (hW : IsOpen W)
    (hE : HasEulerClass π W e E) (hinj0 : IsInjectiveMulAt E 0) :
    ∃ (τ : singularCocyclesB ℂ X ℂ (2 * e)) (c : ℂ), c ≠ 0 ∧ IsRelCocycleOn Wᶜ univ τ.1 ∧
      ComplexCohomology.pullback π
        (ComplexCohomology.of (2 * e) (Submodule.Quotient.mk τ)) = c • E ∧
      ∀ x ∈ range π, (GermTarget.ofSupport Wᶜ hW.isClosed_compl).IsPureAt τ.1 x := by
  obtain ⟨T, c, hc, ⟨a, rfl⟩, hTW, hTπ⟩ := hE
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨τ, hτφ, hτ⟩ := exists_isRelCocycleOn_mk_eq (S := Wᶜ) φ fun z hz hdz =>
    killsRelCycles_of_pullback_subtype hTW z (by rwa [compl_compl] at hz)
      (boundary_mem_of_eq_zero hdz _)
  rw [← hτφ] at hTπ
  refine ⟨τ, c, hc, hτ, hTπ, ?_⟩
  -- the points near which the cocycle is null
  let 𝒩 : Set (Set X) :=
    {N | IsOpen N ∧ N ⊆ W ∪ range π ∧ KillsRelCycles Wᶜ N τ.1}
  let O : Set X := ⋃ N : 𝒩, (N : Set X)
  have hO : IsOpen O := isOpen_iUnion fun N => N.2.1
  have hkO : KillsRelCycles Wᶜ O τ.1 := hL.killsRelCycles_sUnion hW hτ fun _ h => h
  have hQ : IsClopen (π ⁻¹' O) := by
    refine ⟨⟨?_⟩, hO.preimage π.continuous⟩
    refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
    obtain ⟨ch, ℓ, hch, hℓ, hv⟩ := hL.exists_chart_compl (mem_range_self y)
    obtain ⟨N', z₀, hN', hxN', hN'V, -, -, hprop⟩ := exists_nhd_chain_killsRelCycles ch ℓ hℓ
      hW.isClosed_compl hv (hL.isOpen_union hW) (hch ▸ Or.inr (mem_range_self y))
    refine ⟨π ⁻¹' N', fun y' hy' hy'O => hy ?_, hN'.preimage π.continuous,
      show π y ∈ N' by rw [← hch]; exact hxN'⟩
    have hk := hprop τ.1 (hτ.mono (subset_univ _)) O hO (π y')
      ⟨⟨hy'O, hy'⟩, disjoint_left.1 hL.disjoint (mem_range_self y')⟩ hkO
    exact mem_iUnion.2 ⟨⟨N', hN', hN'V, hk⟩, show π y ∈ N' by rw [← hch]; exact hxN'⟩
  obtain ⟨f, hf, hf0, hf1⟩ := exists_indicator_cocycle hQ
  have hzero : KillsRelCycles univ univ f := by
    refine killsRelCycles_of_isInjectiveMulAt hc hTπ hinj0 hf ?_
    let τP := singularCochainTransport ℂ π (2 * e) τ.1
    have hτP : singularCoboundary ℂ P ℂ (2 * e) τP = 0 := by
      rw [← singularCochainTransport_singularCoboundary, mem_singularCocycles_iff.1 τ.2, map_zero]
    have hu : singularCoboundary ℂ P ℂ (2 * e + 0)
        (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * e) 0 (2 * e + 0) τP f) = 0 :=
      mem_singularCocycles_iff.1 (cochainCup_mem_singularCocycles _
        (mem_singularCocycles_iff.2 hτP) (mem_singularCocycles_iff.2 hf))
    have hkQ : KillsRelCycles univ (π ⁻¹' O) τP := fun z hz hdz =>
      value_transport_eq_zero π hkO hz (eq_zero_of_mem_sdiff_univ hdz)
    refine KillsRelCycles.mono ?_ (union_compl_self (π ⁻¹' O)).ge
    refine KillsRelCycles.union isClosed_univ hQ.isOpen hQ.compl.isOpen
      (isRelCocycleOn_univ_iff.2 fun σ _ => congrFun hu σ)
      (killsRelCycles_of_sub (T' := (1 : ℂ) • τP)
        (killsRelCycles_of_isVanishingOn (isVanishingOn_cup_sub_smul τP hf1))
        (by rw [one_smul]; exact hkQ))
      (killsRelCycles_of_isVanishingOn ?_) fun i _ T _ => by
        rw [inter_compl_self]
        exact killsRelCycles_empty T
    have := isVanishingOn_cup_sub_smul τP (b := f) (r := 0) (W := (π ⁻¹' O)ᶜ) (fun σ hσ => by
      simpa using hf0 σ hσ)
    rwa [zero_smul, sub_zero] at this
  intro x hx
  obtain ⟨ch, ℓ, rfl, hℓ, hv⟩ := hL.exists_chart_compl hx
  refine isPureAt_ofSupport_of_linear ch ℓ hℓ hW.isClosed_compl hv isOpen_univ (mem_univ _) hτ
    fun N hN hxN hk => ?_
  obtain ⟨y, hy⟩ := hx
  have hyO : y ∈ π ⁻¹' O := mem_iUnion.2 ⟨⟨N ∩ (W ∪ range π), hN.inter (hL.isOpen_union hW),
    inter_subset_right, hk.mono inter_subset_left⟩, ⟨hy ▸ hxN, Or.inr (mem_range_self y)⟩⟩
  have h1 := hf1 (SingularSimplex.vertexAt y) fun t => by rwa [toMap_vertexAt_apply]
  have h0 := hzero.isVanishingOn_zero (SingularSimplex.vertexAt y) fun _ => mem_univ _
  rw [Pi.sub_apply, h0, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

end IsLinearStratum

variable [Small.{0} X] [T2Space X]

/-- **Division.**  A class vanishing on `W` pulls back to a multiple of the Euler class of the
stratum. -/
theorem exists_mul_of_stratum (hL : IsLinearStratum π W d e) (hW : IsOpen W)
    (hE : HasEulerClass π W e E) (hinj0 : IsInjectiveMulAt E 0) {q : ℕ}
    {z : ComplexCohomology X} (hz : IsPureDegree q z)
    (hzW : ComplexCohomology.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)) z = 0) :
    ∃ z', IsPureDegree (q - 2 * e) z' ∧ ComplexCohomology.pullback π z = E * z' := by
  obtain ⟨τ, c, hc, hτ, hτπ, hpure⟩ := hL.exists_pure_cocycle hW hE hinj0
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  have hV := hL.isOpen_union hW
  have hφV : IsRelCocycleOn univ (W ∪ range π) φ.1 := isRelCocycleOn_univ_iff.2 (by
    rw [mem_singularCocycles_iff.1 φ.2]; exact isVanishingOn_zero _ _)
  obtain ⟨Y, hY, hYφ⟩ := exists_relCocycle_of_killsRelCycles (S := Wᶜ) hφV
    ((killsRelCycles_of_pullback_subtype hzW).mono fun x hx => not_not.1 hx.2)
  have hval : ∀ w : singularChain P q, singularChainBoundary P q w = 0 →
      Finsupp.linearCombination ℤ (singularCochainTransport ℂ π q φ.1) w =
        Finsupp.linearCombination ℤ (singularCochainTransport ℂ π q Y) w := fun w hw => by
    rw [← linearCombination_singularChainTransport (R := ℂ),
      ← linearCombination_singularChainTransport (R := ℂ),
      hYφ _ (singularChainBoundary_transport_eq_zero π hw)]
  rcases lt_or_ge q (2 * e) with hq | hq
  · refine ⟨0, ⟨0, (map_zero _).symm⟩, ?_⟩
    rw [mul_zero, pullback_of_mk]
    refine eq_zero_of_forall_evalCycle fun n w hw => ?_
    rcases eq_or_ne q n with rfl | hne
    · rw [evalCycle_of_mk, coe_singularCocycleMap, ← singularCochainTransport_eq_map, hval w hw]
      exact value_transport_eq_zero π (hL.killsRelCycles_of_lt hW hV Subset.rfl hq hY)
        ((mem_singularChainsIn_iff w).2 fun _ _ _ => Or.inr (mem_range_self _)) hw
    · exact evalCycle_of_ne _ _ hne _
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨b, hb, hprod, -⟩ := exists_cochain_factor hV hW.isClosed_compl subset_union_right
    (fun x hx => hL.isAcyclicAt hx) (even_two_mul e) (hτ.mono (subset_univ _)) hpure hY
  let B : singularCocyclesB ℂ P ℂ j := ⟨b, mem_singularCocycles_iff.2 hb⟩
  refine ⟨c • ComplexCohomology.of j (Submodule.Quotient.mk B), ?_, ?_⟩
  · rw [show 2 * e + j - 2 * e = j by omega]
    exact ⟨c • Submodule.Quotient.mk B, (map_smul _ _ _).symm⟩
  rw [mul_smul_comm, ← smul_mul_assoc, ← hτπ, pullback_of_mk, pullback_of_mk, ← sub_eq_zero]
  refine eq_zero_of_forall_evalCycle fun n w hw => ?_
  rw [map_sub]
  rcases eq_or_ne (2 * e + j) n with rfl | hne
  · rw [evalCycle_of_mk, evalCycle_mul_of w hw rfl, coe_singularCocycleMap, coe_singularCocycleMap,
      ← singularCochainTransport_eq_map, ← singularCochainTransport_eq_map, hval w hw,
      hprod w hw, sub_self]
  · exact (congrArg₂ (· - ·) (evalCycle_of_ne w hw hne _)
      (evalCycle_mul_of_ne w hw hne _ _)).trans (sub_self 0)

variable [T2Space P] {A : Type*} [Group A] [Fintype A] [MulAction A P] [ContinuousConstSMul A P]

/-- **Vanishing.**  A class vanishing on `W` and on the cover of the stratum vanishes on the union
of `W` and the stratum, when multiplication by the Euler class is injective in the complementary
degree. -/
theorem eq_zero_of_stratum (hL : IsLinearStratum π W d e) (hW : IsOpen W)
    (hE : HasEulerClass π W e E) (hinj0 : IsInjectiveMulAt E 0)
    (hπA : ∀ (a : A) y, π (a • y) = π y) (hfib : ∀ y y', π y = π y' → ∃ a : A, a • y = y')
    (hproper : ∀ x ∈ range π, ∀ U : Set P, IsOpen U → π ⁻¹' {x} ⊆ U →
      ∃ N, IsOpen N ∧ x ∈ N ∧ π ⁻¹' N ⊆ U)
    (hP : ∀ y : P, IsAcyclicAt y) {q : ℕ} (hinj : ∀ j, 2 * e + j = q → IsInjectiveMulAt E j)
    {z : ComplexCohomology X} (hz : IsPureDegree q z)
    (hzW : ComplexCohomology.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(W, X)) z = 0)
    (hzπ : ComplexCohomology.pullback π z = 0) :
    ComplexCohomology.pullback
      (⟨Subtype.val, continuous_subtype_val⟩ : C((W ∪ range π : Set X), X)) z = 0 := by
  obtain ⟨τ, c, hc, hτ, hτπ, hpure⟩ := hL.exists_pure_cocycle hW hE hinj0
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  refine pullback_subtype_eq_zero (killsRelCycles_of_stratum hπA hfib (hL.isOpen_union hW)
    hW.isClosed_compl hL.range_eq hproper (fun x hx => hL.isAcyclicAt hx) hP (even_two_mul e)
    (hτ.mono (subset_univ _)) hpure
    (fun j hj b hb hk => killsRelCycles_of_isInjectiveMulAt hc hτπ (hinj j hj) hb hk)
    (isRelCocycleOn_univ_iff.2 (by
      rw [mem_singularCocycles_iff.1 φ.2]; exact isVanishingOn_zero _ _))
    (killsRelCycles_transport_of_pullback hzπ)
    ((killsRelCycles_of_pullback_subtype hzW).mono fun x hx => not_not.1 hx.2))

end StableMappingClass.Recon
