/-
At most half of the first cohomology of an interval of levels extends.
-/
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.LevelExtension
import Canon.Lemmas.Duality.CupPairingInvariance

/-!
# At most half of the classes of an interval of levels extend

For an interval of levels and a level `s` in it, the product of two classes with the cut at `s`
is a nondegenerate form in the values on the loops (Poincaré duality in the interval), and it
vanishes on two classes which extend over `X`, by Stokes' formula.

## Main results

* `TopologicalFour.SolvableAlgebraic.two_mul_finrank_extendedValues_le`.
-/

open Set AlgebraicTopology Topology CategoryTheory Simplicial Opposite Module

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {β : C(ℝ × M, X)} {g : X → ℝ}
  {G : Set X} {level : M → ℝ} {r : ℕ} {γ : Fin r → C(Ioo (-1 : ℝ) 1 × unitInterval, M)}

/-- The product of two cochains with the cut at the level `s`, evaluated on a chain. -/
def cutForm (level : M → ℝ) (a b s : ℝ) (z : singularChain M 3) :
    singularCochain M ℚ 1 →ₗ[ℚ] singularCochain M ℚ 1 →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun α' α => Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 α'
        (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 α (levelCut level a b s))) z)
    (fun α α' χ => by rw [map_add, LinearMap.add_apply, linearCombination_add_cochain])
    (fun c α χ => by rw [map_smul, LinearMap.smul_apply, linearCombination_smul_cochain])
    (fun α χ χ' => by
      rw [map_add, LinearMap.add_apply, map_add, linearCombination_add_cochain])
    (fun c α χ => by rw [map_smul, LinearMap.smul_apply, map_smul, linearCombination_smul_cochain])

/-- The cup product with the constant cochain of degree zero. -/
theorem cochainCupAux_const (α : singularCochain M ℚ 1) (c : ℚ) :
    (cochainCupAux (LinearMap.mul ℚ ℚ) 1 0 1 α fun _ => c : singularCochain M ℚ 1) = c • α :=
  funext fun σ => (cochainCup_const_right (LinearMap.mul ℚ ℚ) 1 α c σ).trans (mul_comm _ _)

/-- The product with the indicator of the levels from `s` on takes on the loops of one height
the values of the cocycle, times the indicator. -/
theorem curveValues_cup_upperIndicator (hlev : ∀ k t z, level (γ k (t, z)) = t) (s : ℝ)
    (α : singularCochain M ℚ 1) {t : Ioo (-1 : ℝ) 1} {c : ℚ}
    (hc : (if s ≤ (t : ℝ) then (1 : ℚ) else 0) = c) :
    curveValues γ t (cochainCupAux (LinearMap.mul ℚ ℚ) 1 0 1 α (upperIndicator level s)) =
      c • curveValues γ t α := by
  rw [← map_smul, ← cochainCupAux_const]
  funext l
  have hmem : loopChain (γ l) t ∈ singularChainsIn M (level ⁻¹' {(t : ℝ)}) 1 :=
    loopChain_mem fun z => hlev l t z
  have hc' : IsVanishingOn (upperIndicator level s - fun _ => c) (level ⁻¹' {(t : ℝ)}) :=
    fun σ hσ => by
      rw [Pi.sub_apply, upperIndicator, show level (SingularSimplex.toMap σ _) = (t : ℝ)
        from hσ _, hc, sub_self]
  have h1 := (hc'.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 1 α).linearCombination_eq_zero hmem
  rw [map_sub, linearCombination_sub_cochain, sub_eq_zero] at h1
  exact h1

variable [T2Space M] [CompactSpace M] {O : singularChain M 3 → M → Prop} {a b s : ℝ}

omit [T2Space M] in
/-- The product with the cut at `s` of a cocycle of the interval is represented by a cocycle with
compact support in the interval. -/
theorem exists_cutCocycle (hopen : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsOpen (band level a b))
    (hclosed : ∀ a b : ℝ, -1 < a → b < 1 → IsClosed (level ⁻¹' Icc a b)) (ha : -1 ≤ a)
    (hb : b ≤ 1) (hs : s ∈ Ioo a b) {α : singularCochain M ℚ 1}
    (hα : α ∈ cocyclesOn (band level a b) 1) :
    ∃ Φ ∈ compactSupportCocycles (band level a b) 2,
      IsVanishingOn (Φ - cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 α (levelCut level a b s))
        (band level a b) ∧ IsVanishingOn Φ (level ⁻¹' {s})ᶜ := by
  have hS : IsClosed (level ⁻¹' {s}) := by
    have := hclosed s s (ha.trans_lt hs.1) (hs.2.trans_le hb)
    rwa [Icc_self] at this
  have hSU : level ⁻¹' {s} ⊆ band level a b := fun x hx => by
    show level x ∈ Ioo a b
    rw [show level x = s from hx]
    exact hs
  have hκ := (isVanishingOn_levelCut hopen ha hb hs).cochainCupAux_right
    (LinearMap.mul ℚ ℚ) 1 2 α
  obtain ⟨Φ, hd, h1, h2⟩ := exists_isVanishingOn_coboundary_union (R := ℚ) (hopen a b ha hb)
    hS.isOpen_compl (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 α (levelCut level a b s))
    (cup_mem_cocyclesOn (p := 1) (q := 1) hα levelCut_mem_cocyclesOn)
    (hκ.singularCoboundary ℚ)
  have hΦ : IsVanishingOn Φ (level ⁻¹' {s})ᶜ := by
    have h := h2.add hκ
    rwa [sub_add_cancel] at h
  have hcover : band level a b ∪ (level ⁻¹' {s})ᶜ = univ :=
    eq_univ_of_forall fun x => (em (x ∈ level ⁻¹' {s})).imp (fun h => hSU h) id
  rw [hcover] at hd
  exact ⟨Φ, ⟨⟨_, hS.isCompact, hSU, hΦ⟩, isVanishingOn_univ_iff.1 hd⟩, h1, hΦ⟩

variable {V : Matrix (Fin r) (Fin r) ℚ}

omit [CompactSpace M] in
/-- **Nondegeneracy.**  A cocycle of the interval whose product with the cut at `s` pairs to zero
with all cocycles of the interval has the value zero on the loops. -/
theorem curveValues_eq_zero_of_cutCocycle (hO : IsOrientation O)
    (hS : SurfaceLevels O level γ V) (ha : -1 ≤ a) (hb : b ≤ 1) (hs : s ∈ Ioo a b)
    {α : singularCochain M ℚ 1} (hα : α ∈ cocyclesOn (band level a b) 1)
    {Φ : singularCochain M ℚ 2} (hΦ : Φ ∈ compactSupportCocycles (band level a b) 2)
    (hΦα : IsVanishingOn (Φ - cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 α (levelCut level a b s))
      (band level a b))
    (hzero : ∀ ψ ∈ cocyclesOn (band level a b) 1,
      Oriented.cupPairing O (band level a b) ψ Φ = 0)
    {t : Ioo (-1 : ℝ) 1} (ht : (t : ℝ) ∈ Ioo a b) : curveValues γ t α = 0 := by
  have hab : a < b := hs.1.trans hs.2
  obtain ⟨η, ⟨L, hL, hLU, hηL⟩, hη⟩ := mem_compactSupportCoboundaries_succ.1
    (mem_compactSupportCoboundaries_of_forall_cupPairing hO (by norm_num)
      (hS.isOpen_band a b ha hb) (show 1 + 2 = 3 from rfl) hΦ hzero)
  obtain ⟨a', b', ha', hb', hL'⟩ :=
    exists_band_subset_of_isCompact hS.isOpen_band ha hab hb hL hLU
  set k := upperIndicator level s with hk
  set U := band level a b with hU
  -- the product with the indicator, corrected
  set ω : singularCochain M ℚ 1 := cochainCupAux (LinearMap.mul ℚ ℚ) 1 0 1 α k + η with hω
  have hωc : ω ∈ cocyclesOn U 1 := by
    have hl : singularCoboundary ℚ M ℚ 1 (cochainCupAux (LinearMap.mul ℚ ℚ) 1 0 1 α k) =
        cochainCupAux (LinearMap.mul ℚ ℚ) 2 0 2 (singularCoboundary ℚ M ℚ 1 α) k +
          (-1 : ℤ) ^ 1 • cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 α
            (singularCoboundary ℚ M ℚ 0 k) :=
      singularCoboundary_cochainCupAux _ 1 0 α k
    rw [mem_cocyclesOn, hω, map_add, hη, hl, pow_one, neg_smul, one_smul]
    have h1 := (mem_cocyclesOn.1 hα).cochainCupAux_left (LinearMap.mul ℚ ℚ) 0 2 k
    have h2 := (isVanishingOn_levelCut_sub (level := level) (a := a) (b := b)
      (s := s)).cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 2 α
    rw [map_sub] at h2
    have h := h1.add (hΦα.add h2)
    rw [sub_add_sub_cancel] at h
    rw [add_assoc, neg_add_eq_sub]
    exact h
  have hval : ∀ (u : Ioo (-1 : ℝ) 1) (c : ℚ), (u : ℝ) ∉ Ioo a' b' →
      (if s ≤ (u : ℝ) then (1 : ℚ) else 0) = c →
      curveValues γ u ω = c • curveValues γ u α := fun u c hu hc => by
    rw [hω, map_add, curveValues_cup_upperIndicator hS.level_curve s α hc, add_eq_left]
    funext l
    exact hηL.linearCombination_eq_zero (loopChain_mem fun z hzL => hu (by
      rw [← hS.level_curve l u z]
      exact hL' hzL))
  obtain ⟨lo, hlo₁, hlo₂⟩ := exists_between (lt_min hs.1 ha')
  obtain ⟨hi, hhi₁, hhi₂⟩ := exists_between (max_lt hs.2 hb')
  have hlos : lo < s := hlo₂.trans_le (min_le_left _ _)
  have hshi : s < hi := (le_max_left _ _).trans_lt hhi₁
  let tlo : Ioo (-1 : ℝ) 1 := ⟨lo, ha.trans_lt hlo₁, (hlos.trans hs.2).trans_le hb⟩
  let thi : Ioo (-1 : ℝ) 1 := ⟨hi, (ha.trans_lt hs.1).trans hshi, hhi₂.trans_le hb⟩
  have h0 := hval tlo 0 (fun h => lt_asymm h.1 (hlo₂.trans_le (min_le_right _ _)))
    (if_neg hlos.not_ge)
  have h1 := hval thi 1 (fun h => lt_asymm h.2 ((le_max_right _ _).trans_lt hhi₁))
    (if_pos hshi.le)
  have hlo' : (tlo : ℝ) ∈ Ioo a b := ⟨hlo₁, hlos.trans hs.2⟩
  have hhi' : (thi : ℝ) ∈ Ioo a b := ⟨hs.1.trans hshi, hhi₂⟩
  rw [zero_smul, curveValues_eq hS.level_curve hS.curve_closed hωc hlo' hhi'] at h0
  rw [h0, one_smul, curveValues_eq hS.level_curve hS.curve_closed hα hhi' ht] at h1
  exact h1.symm

variable [PreconnectedSpace M] [T2Space X] {O' : singularChain X 4 → X → Prop}

/-- **Isotropy.**  The product with the cut vanishes on two cocycles which extend over `X`. -/
theorem cutForm_slice_eq_zero (hO : IsOrientation O) (hO' : IsOrientation O')
    (hE : EndLevels β level g G) (ha : -1 ≤ a) (hb : b ≤ 1) (hs : s ∈ Ioo a b)
    (hopen : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → IsOpen (band level a b)) {z₁ z₂ : singularChain M 3}
    (hz₁ : z₁ ∈ singularChainsIn M (band level a b) 3)
    (hz₂ : z₂ ∈ singularChainsIn M (level ⁻¹' {s})ᶜ 3)
    (hz : IsOrientedFundamentalChain O univ (z₁ + z₂)) {α' α : singularCochain X ℚ 1}
    (hα' : α' ∈ cocyclesOn (band g a b) 1) (hα : α ∈ cocyclesOn (band g a b) 1) :
    cutForm level a b s z₁ (singularCochainMap ℚ ℚ 1 (End.slice β (-1)) α')
      (singularCochainMap ℚ ℚ 1 (End.slice β (-1)) α) = 0 := by
  set U := band g a b with hUdef
  have hU : IsOpen U := hE.isOpen_band a b ha hb
  have hSc : IsClosed (g ⁻¹' {s}) := by
    have := hE.isClosed_preimage_Icc s s (ha.trans_lt hs.1) (hs.2.trans_le hb)
    rwa [Icc_self] at this
  have hcover : ∀ p, p ∈ U ∨ p ∈ (g ⁻¹' {s})ᶜ := fun p => by
    by_cases hp : g p = s
    · left
      show g p ∈ Ioo a b
      rw [hp]
      exact hs
    · exact Or.inr hp
  set Θ : singularCochain X ℚ 3 := cochainCupAux (LinearMap.mul ℚ ℚ) 1 2 3 α'
    (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 α (levelCut g a b s)) with hΘ
  have hκ := isVanishingOn_levelCut hE.isOpen_band ha hb hs
  have hΘA : Θ ∈ cocyclesOn U 3 := cup_mem_cocyclesOn (p := 1) (q := 2) hα'
    (cup_mem_cocyclesOn (p := 1) (q := 1) hα levelCut_mem_cocyclesOn)
  have hΘB : IsVanishingOn (singularCoboundary ℚ X ℚ 3 Θ) (g ⁻¹' {s})ᶜ :=
    ((hκ.cochainCupAux_right _ 1 2 α).cochainCupAux_right _ 1 3 α').singularCoboundary ℚ
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_isOrientedFundamentalChain_add hO'
    (hE.isCompact_core 0) hU hSc.isOpen_compl fun p _ => hcover p
  have h0 : Finsupp.linearCombination ℤ Θ (singularChainBoundary X 4 (x + y)) = 0 := by
    rw [← linearCombination_singularCoboundary_eq (R := ℚ) 3 Θ, map_add,
      (mem_cocyclesOn.1 hΘA).linearCombination_eq_zero hx, hΘB.linearCombination_eq_zero hy,
      add_zero]
  have hpre : End.slice β (-1) ⁻¹' (g ⁻¹' {s})ᶜ = (level ⁻¹' {s})ᶜ := by
    ext v
    show ¬g (β (-1, v)) = s ↔ ¬level v = s
    rw [hE.apply_end]
  have h := (linearCombination_boundary_eq_zero_iff hO hO' (by norm_num) hE.isOpenEmbedding
    hE.isClosed_end (hE.isCompact_core 0) hU hSc.isOpen_compl (fun p _ => hcover p)
    ((mem_cocyclesOn.1 hΘA).mono inter_subset_right) (hΘB.mono inter_subset_right) hxy
    (singularChainBoundary_mem_singularChainsIn (n := 4) hx)
    (singularChainBoundary_mem_singularChainsIn (n := 4) hy) (map_add _ x y) (z₁ := z₁) (z₂ := z₂)
    (by rwa [hUdef, hE.preimage_band]) (by rwa [hpre]) hz).1 h0
  rw [hΘ, singularCochainMap_cochainCupAux, singularCochainMap_cochainCupAux,
    singularCochainMap_levelCut (End.slice β (-1)) (fun v => hE.apply_end _ v), map_add,
    (((isVanishingOn_levelCut hopen ha hb hs).cochainCupAux_right _ 1 2 _).cochainCupAux_right
      _ 1 3 _).linearCombination_eq_zero hz₂, add_zero] at h
  exact h

/-- **At most half of the classes of an interval extend.** -/
theorem two_mul_finrank_extendedValues_le (hO : IsOrientation O) (hO' : IsOrientation O')
    (hS : SurfaceLevels O level γ V) (hE : EndLevels β level g G) (ha : -1 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : 2 * finrank ℚ (extendedValues β g γ a b) ≤ r := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_between hab
  have hs : s ∈ Ioo a b := ⟨hs₁, hs₂⟩
  let t : Ioo (-1 : ℝ) 1 := ⟨s, ha.trans_lt hs₁, hs₂.trans_le hb⟩
  have hopen := hS.isOpen_band a b ha hb
  set S : Set M := level ⁻¹' {s}
  have hSc : IsClosed S := by
    have := hS.isClosed_preimage_Icc s s (ha.trans_lt hs₁) (hs₂.trans_le hb)
    rwa [Icc_self] at this
  have hSU : S ⊆ band level a b := fun x hx => by
    show level x ∈ Ioo a b
    rw [show level x = s from hx]
    exact hs
  obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ := exists_isOrientedFundamentalChain_add hO
    (isCompact_univ (X := M)) hopen hSc.isOpen_compl fun v _ =>
      (em (v ∈ S)).imp (fun h => hSU h) id
  set Z := cocyclesOn (band level a b) 1
  set i := singularCochainMap ℚ ℚ 1 (End.slice β (-1))
  set F := cutForm level a b s z₁
  -- the pairing with the product by the cut is the form
  have hpair : ∀ α ∈ Z, ∃ Φ ∈ compactSupportCocycles (band level a b) 2,
      IsVanishingOn (Φ - cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 α (levelCut level a b s))
        (band level a b) ∧
      ∀ α' ∈ Z, Oriented.cupPairing O (band level a b) α' Φ = F α' α := fun α hα => by
    obtain ⟨Φ, hΦ, hΦα, hΦs⟩ :=
      exists_cutCocycle hS.isOpen_band hS.isClosed_preimage_Icc ha hb hs hα
    refine ⟨Φ, hΦ, hΦα, fun α' hα' => ?_⟩
    rw [cupPairing_eq_add hO hopen (by norm_num) hα' hΦ.2 hSc.isCompact hSU hΦs (subset_univ S)
      hz₁ hz₂ hz, map_add,
      (hΦs.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3 α').linearCombination_eq_zero hz₂,
      add_zero]
    have h := (hΦα.cochainCupAux_right (LinearMap.mul ℚ ℚ) 1 3 α').linearCombination_eq_zero hz₁
    rwa [map_sub, linearCombination_sub_cochain, sub_eq_zero] at h
  -- values and sections
  set Q := Z.map (curveValues γ t)
  set R := extendedValues β g γ a b
  obtain ⟨sQ, hsQ⟩ := ((curveValues γ t).submoduleMap Z).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (LinearMap.submoduleMap_surjective _ _))
  let vR : cocyclesOn (band g a b) 1 →ₗ[ℚ] R :=
    (((curveValues γ t).comp i).comp (Submodule.subtype _)).codRestrict R fun α =>
      ⟨α.1, α.2, fun u hu => curveValues_eq hS.level_curve hS.curve_closed
        (hE.slice_mem_cocyclesOn α.2 _) hu hs⟩
  obtain ⟨sR, hsR⟩ := vR.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun w => by
    obtain ⟨α, hα, h⟩ := w.2
    exact ⟨⟨α, hα⟩, Subtype.ext (h t hs)⟩)
  have hsQ' : ∀ q, curveValues γ t (sQ q).1 = q.1 := fun q =>
    congrArg Subtype.val (LinearMap.congr_fun hsQ q)
  have hsR' : ∀ w, curveValues γ t (i (sR w).1) = w.1 := fun w =>
    congrArg Subtype.val (LinearMap.congr_fun hsR w)
  let T : R →ₗ[ℚ] Module.Dual ℚ Q :=
    (F.compl₁₂ (Z.subtype ∘ₗ sQ) ((i ∘ₗ Submodule.subtype _) ∘ₗ sR)).flip
  have hT : ∀ w, ∀ α' ∈ Z, ∀ hq : curveValues γ t α' ∈ Q,
      T w ⟨curveValues γ t α', hq⟩ = F α' (i (sR w).1) := fun w α' hα' hq => by
    obtain ⟨Φ, hΦ, -, hΦF⟩ := hpair _ (hE.slice_mem_cocyclesOn (sR w).2 (-1))
    set α'' := (sQ ⟨curveValues γ t α', hq⟩).1
    have hd : α'' - α' ∈ coboundariesOn (band level a b) 1 :=
      hS.mem_coboundariesOn a b ha hb _ (Submodule.sub_mem _ (sQ _).2 hα') fun k u hu => by
        refine congrFun (show curveValues γ u (α'' - α') = 0 from ?_) k
        rw [curveValues_eq hS.level_curve hS.curve_closed (Submodule.sub_mem _ (sQ _).2 hα') hu
          (show (t : ℝ) ∈ Ioo a b from hs), map_sub]
        exact sub_eq_zero.2 (hsQ' _)
    have h := Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO hopen (show 1 + 2 = 3 from rfl)
      hd hΦ
    rw [Oriented.cupPairing_sub_left hO hopen (show 1 + 2 = 3 from rfl) (sQ _).2 hα' hΦ,
      hΦF _ (sQ _).2, hΦF _ hα', sub_eq_zero] at h
    exact h
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun w hw => Subtype.ext ?_
    obtain ⟨Φ, hΦ, hΦα, hΦF⟩ := hpair _ (hE.slice_mem_cocyclesOn (sR w).2 (-1))
    rw [← hsR' w]
    refine curveValues_eq_zero_of_cutCocycle hO hS ha hb hs
      (hE.slice_mem_cocyclesOn (sR w).2 (-1)) hΦ hΦα (fun α' hα' => ?_) hs
    rw [hΦF α' hα', ← hT w α' hα' ⟨α', hα', rfl⟩, hw, LinearMap.zero_apply]
  have hRQ : R ≤ Q := fun w hw => by
    obtain ⟨α, hα, h⟩ := hw
    exact ⟨_, hE.slice_mem_cocyclesOn hα _, h t hs⟩
  have hrange : LinearMap.range T ≤ (R.comap Q.subtype).dualAnnihilator := by
    rintro _ ⟨w, rfl⟩
    refine (Submodule.mem_dualAnnihilator _).2 fun q hq => ?_
    obtain ⟨α, hα, h⟩ := (hq : q.1 ∈ R)
    have hq' : q = ⟨curveValues γ t (i α), by rw [h t hs]; exact q.2⟩ :=
      Subtype.ext (h t hs).symm
    rw [hq', hT w _ (hE.slice_mem_cocyclesOn hα _)]
    exact cutForm_slice_eq_zero hO hO' hE ha hb hs hS.isOpen_band hz₁ hz₂ hz hα (sR w).2
  have h1 : finrank ℚ R ≤ finrank ℚ (R.comap Q.subtype).dualAnnihilator := by
    rw [← LinearMap.finrank_range_of_inj hinj]
    exact Submodule.finrank_mono hrange
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (R.comap Q.subtype)
  have h3 : finrank ℚ (R.comap Q.subtype) = finrank ℚ R :=
    (Submodule.comapSubtypeEquivOfLe hRQ).finrank_eq
  have h4 : finrank ℚ Q ≤ r := (Submodule.finrank_le Q).trans_eq (Module.finrank_fin_fun ℚ)
  omega

end TopologicalFour.SolvableAlgebraic
