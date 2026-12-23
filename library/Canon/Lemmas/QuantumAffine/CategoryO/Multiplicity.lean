import Canon.Lemmas.QuantumAffine.CategoryO.Classification
import Canon.Lemmas.QuantumAffine.CategoryO.LWeight
import Canon.Lemmas.QuantumAffine.CategoryO.Series

/-!
# The ℓ-weights determine the multiplicities

Above a fixed weight an object of category `O` has the ℓ-weight dimensions of a finite sum of the
simple modules `L(Ψ)`, with its multiplicities as coefficients.  The dimensions of the `L(Ψ)` are
triangular, so a linear relation between ℓ-weight dimensions of objects holds between their
multiplicities.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.eq_of_isHighestVector`: the ℓ-weight of `L(Ψ)` is `Ψ`.
* `QuantumGroup.QuantumAffine.CategoryO.seriesMultiplicity_eq_sum`: the linear relations.
-/

open Module

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {U V W : Type} [AddCommGroup U] [Module ℂ U] [Module (borel C q) U]
  [IsScalarTower ℂ (borel C q) U] [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W] [Module (borel C q) W]
  [IsScalarTower ℂ (borel C q) W]

/-- A simple highest ℓ-weight module has a highest vector. -/
theorem exists_isHighestVector {Ψ : I → PowerSeries ℂ} (h : Borel.IsSimpleOfLWeight C q V Ψ) :
    ∃ v : V, v ≠ 0 ∧ IsHighestVector C q Ψ v := by
  obtain ⟨hs, -, v, hgen, he, hphi⟩ := h
  refine ⟨v, ?_, he, fun i m _ => ?_⟩
  · rintro rfl
    have := IsSimpleModule.nontrivial (borel C q) V
    rw [Submodule.span_zero_singleton] at hgen
    exact bot_ne_top hgen
  obtain ⟨_, h⟩ := hphi i m
  exact h

/-- A nonzero highest vector of a simple module makes it `L(Ψ)`. -/
theorem isSimpleOfLWeight_of_highest (hB : BorelModes C q) [IsSimpleModule (borel C q) V]
    {Ψ : I → PowerSeries ℂ} {v : V} (hv : IsHighestVector C q Ψ v) (h0 : v ≠ 0) :
    Borel.IsSimpleOfLWeight C q V Ψ :=
  ⟨inferInstance, hv.constantCoeff_ne_zero hB h0, v,
      IsSimpleModule.span_singleton_eq_top _ h0, hv.1,
    fun i m => ⟨hB.phi_mem i m, hv.2 i m _⟩⟩

/-- The dimensions of weight spaces are additive. -/
theorem finrank_weightSpace_add (hV : Borel.IsCategoryO C q V) (f : U →ₗ[borel C q] V)
    (g : V →ₗ[borel C q] W) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) (ω : I → ℂˣ) :
    finrank ℂ (Borel.weightSpace C q V ω) =
      finrank ℂ (Borel.weightSpace C q U ω) + finrank ℂ (Borel.weightSpace C q W ω) := by
  set P := Borel.weightSpace C q V ω
  have := hV.2.1 ω
  set g' : P →ₗ[ℂ] W := (g.restrictScalars ℂ) ∘ₗ P.subtype
  have hrange : LinearMap.range g' = Borel.weightSpace C q W ω := by
    rw [LinearMap.range_comp, Submodule.range_subtype, map_weightSpace_eq hV.1 g hg ω]
  set e : Borel.weightSpace C q U ω →ₗ[ℂ] P :=
    (f.restrictScalars ℂ).restrict fun u hu => (mem_weightSpace_iff_map f hf).1 hu
  have he : LinearMap.range e = LinearMap.ker g' := by
    ext ⟨v, hv⟩
    constructor
    · rintro ⟨⟨u, hu⟩, h⟩
      rw [← h]
      exact (hfg ▸ LinearMap.mem_range_self f u : f u ∈ LinearMap.ker g)
    · intro h
      obtain ⟨u, hu⟩ := (hfg.symm ▸ (show v ∈ LinearMap.ker g from h) : v ∈ LinearMap.range f)
      exact ⟨⟨u, (mem_weightSpace_iff_map f hf).2 (hu.symm ▸ hv)⟩, Subtype.ext hu⟩
  have hinj : Function.Injective e := fun a b h => Subtype.ext (hf (congrArg Subtype.val h))
  have h1 := LinearMap.finrank_range_add_finrank_ker g'
  rw [hrange, ← he, LinearMap.finrank_range_of_inj hinj] at h1
  omega

/-- The dimensions of the weight spaces of a submodule and its quotient. -/
theorem finrank_weightSpace_submodule (hV : Borel.IsCategoryO C q V)
    (K : Submodule (borel C q) V) (ω : I → ℂˣ) :
    finrank ℂ (Borel.weightSpace C q V ω) =
      finrank ℂ (Borel.weightSpace C q K ω) + finrank ℂ (Borel.weightSpace C q (V ⧸ K) ω) :=
  finrank_weightSpace_add hV K.subtype K.mkQ (Submodule.injective_subtype K)
    (Submodule.mkQ_surjective K) (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) ω

/-- The multiplicities in a submodule and its quotient. -/
theorem seriesMultiplicity_submodule (K : Submodule (borel C q) V) (Ψ : I → PowerSeries ℂ) :
    seriesMultiplicity C q V Ψ =
      seriesMultiplicity C q K Ψ + seriesMultiplicity C q (V ⧸ K) Ψ :=
  seriesMultiplicity_add Ψ K.subtype K.mkQ (Submodule.injective_subtype K)
    (Submodule.mkQ_surjective K) (by rw [Submodule.range_subtype, Submodule.ker_mkQ])

/-- The dimensions of the ℓ-weight spaces of a submodule and its quotient. -/
theorem finrank_lWeightPart_submodule (hB : BorelModes C q) (hV : Borel.IsCategoryO C q V)
    (K : Submodule (borel C q) V) {Φ : I → PowerSeries ℂ}
    (hΦ : ∀ i, PowerSeries.constantCoeff (Φ i) ≠ 0) :
    finrank ℂ (lWeightPart hB V Φ) =
      finrank ℂ (lWeightPart hB K Φ) + finrank ℂ (lWeightPart hB (V ⧸ K) Φ) :=
  finrank_lWeightPart_add hB hV K.subtype K.mkQ (Submodule.injective_subtype K)
    (Submodule.mkQ_surjective K) (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hΦ

/-- The weights of a submodule are weights of the module. -/
theorem weightSpace_submodule_eq_bot (K : Submodule (borel C q) V) {χ : I → ℂˣ}
    (h : Borel.weightSpace C q V χ = ⊥) : Borel.weightSpace C q K χ = ⊥ :=
  eq_bot_iff.2 fun _ hk => (Submodule.mem_bot ℂ).2 <| Subtype.ext <| (Submodule.mem_bot ℂ).1
    (h ▸ (mem_weightSpace_iff_map K.subtype (Submodule.injective_subtype K)).1 hk)

/-- The weights of a quotient are weights of the module. -/
theorem weightSpace_quotient_eq_bot (hV : Borel.IsCategoryO C q V) (K : Submodule (borel C q) V)
    {χ : I → ℂˣ} (h : Borel.weightSpace C q V χ = ⊥) :
    Borel.weightSpace C q (V ⧸ K) χ = ⊥ :=
  (map_weightSpace_eq hV.1 K.mkQ (Submodule.mkQ_surjective K) χ).symm.trans
    ((congrArg (Submodule.map _) h).trans (Submodule.map_bot _))

variable (C q) in
/-- The weight `χ` lies above `ω`. -/
def IsAbove (ω χ : I → ℂˣ) : Prop :=
  ∃ β : I → ℕ, ω = lowerWeight C q χ β

variable (C q) in
/-- The constant terms of `Φ` are a weight above `ω`. -/
def IsAboveSeries (ω : I → ℂˣ) (Φ : I → PowerSeries ℂ) : Prop :=
  ∃ χ : I → ℂˣ, (∀ i, (χ i : ℂ) = PowerSeries.constantCoeff (Φ i)) ∧ IsAbove C q ω χ

omit [DecidableEq I] in
/-- Lying above is transitive. -/
theorem IsAbove.trans {ω χ ξ : I → ℂˣ} {β : I → ℕ} (h : IsAbove C q ω χ)
    (hχ : χ = lowerWeight C q ξ β) : IsAbove C q ω ξ := by
  obtain ⟨γ, rfl⟩ := h
  exact ⟨β + γ, by rw [hχ, lowerWeight_add, lowerWeight]⟩

variable (hB : BorelModes C q) (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hB hC hq

/-- **The highest ℓ-weight of a simple module is unique.** -/
theorem eq_of_isHighestVector [IsSimpleModule (borel C q) V] {Ψ Φ : I → PowerSeries ℂ} {v w : V}
    (hv : IsHighestVector C q Ψ v) (h0 : v ≠ 0) (hw : IsHighestVector C q Φ w) (hw0 : w ≠ 0) :
    Φ = Ψ := by
  set ω : I → ℂˣ := fun i => Units.mk0 _ (hv.constantCoeff_ne_zero hB h0 i)
  set χ : I → ℂˣ := fun i => Units.mk0 _ (hw.constantCoeff_ne_zero hB hw0 i)
  have hω := hv.mem_weightSpace hB (ω := ω) fun i => rfl
  have hχ := hw.mem_weightSpace hB (ω := χ) fun i => rfl
  have hgv : Submodule.span (borel C q) {v} = ⊤ := IsSimpleModule.span_singleton_eq_top _ h0
  have hgw : Submodule.span (borel C q) {w} = ⊤ := IsSimpleModule.span_singleton_eq_top _ hw0
  obtain ⟨β, hβ⟩ := exists_eq_lowerWeight hB hq hv hω hgv
    (fun h => hw0 ((Submodule.mem_bot ℂ).1 (h ▸ hχ)))
  obtain ⟨γ, hγ⟩ := exists_eq_lowerWeight hB hq hw hχ hgw
    (fun h => h0 ((Submodule.mem_bot ℂ).1 (h ▸ hω)))
  have hzero : β + γ = 0 := by
    refine lowerWeight_injective hC hq ω ?_
    rw [lowerWeight_zero, lowerWeight_add, ← hβ]
    exact hγ.symm
  rw [(add_eq_zero.1 hzero).1, lowerWeight_zero] at hβ
  rw [hβ, ← lowerWeight_zero (C := C) (q := q) ω, hv.mem_negWeight hB hC hq hω hgv 0] at hχ
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (negWeight_zero_le v hχ)
  funext i
  refine PowerSeries.ext fun m => smul_left_injective ℂ hw0 ?_
  show PowerSeries.coeff m (Φ i) • c • v = PowerSeries.coeff m (Ψ i) • c • v
  rw [← hw.2 i m (hB.phi_mem i m), smul_comm _ c, hv.2 i m, smul_comm]

/-- The ℓ-weight spaces of a simple module lie below the highest, which has a line. -/
theorem lWeightPart_simple {Ψ Φ : I → PowerSeries ℂ} {v : V} [IsSimpleModule (borel C q) V]
    (hv : IsHighestVector C q Ψ v) (h0 : v ≠ 0) {ω χ : I → ℂˣ}
    (hω : ∀ i, (ω i : ℂ) = PowerSeries.constantCoeff (Ψ i))
    (hχ : ∀ i, (χ i : ℂ) = PowerSeries.constantCoeff (Φ i)) (hne : lWeightPart hB V Φ ≠ ⊥) :
    ∃ β : I → ℕ, χ = lowerWeight C q ω β ∧ (β = 0 → Φ = Ψ) := by
  have hvω := hv.mem_weightSpace hB hω
  have hgen : Submodule.span (borel C q) {v} = ⊤ := IsSimpleModule.span_singleton_eq_top _ h0
  have hle := lWeightPart_le_weightSpace hB (V := V) hχ
  obtain ⟨β, hβ⟩ := exists_eq_lowerWeight hB hq hv hvω hgen (χ := χ)
    fun h => hne (le_bot_iff.1 (h ▸ hle))
  refine ⟨β, hβ, fun h => ?_⟩
  rw [h] at hβ
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hwω := hle hw
  rw [hβ, hv.mem_negWeight hB hC hq hvω hgen 0] at hwω
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (negWeight_zero_le v hwω)
  funext i
  refine PowerSeries.ext fun m => ?_
  by_contra hne'
  refine hw0 (Submodule.disjoint_def.1 (End.disjoint_genEigenspace
    (Algebra.lsmul ℂ ℂ V (phiPos hB i m)) hne' ⊤ ⊤) _ (((mem_lWeightPart hB).1 hw).2 i m) ?_)
  refine End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 ?_)
  show phiPos hB i m • c • v = _
  rw [smul_comm, show phiPos hB i m • v = _ from hv.2 i m _, smul_comm]

/-- The top ℓ-weight space of a simple module is a line. -/
theorem finrank_lWeightPart_self [IsSimpleModule (borel C q) V] {Ψ : I → PowerSeries ℂ} {v : V}
    (hv : IsHighestVector C q Ψ v) (h0 : v ≠ 0) :
    finrank ℂ (lWeightPart hB V Ψ) = 1 := by
  set ω : I → ℂˣ := fun i => Units.mk0 _ (hv.constantCoeff_ne_zero hB h0 i)
  have hvω := hv.mem_weightSpace hB (ω := ω) fun i => rfl
  have hmem : v ∈ lWeightPart hB V Ψ := (mem_lWeightPart hB).2
    ⟨fun i => mem_weightSpace.1 hvω i, fun i m =>
      End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 (hv.2 i m _))⟩
  refine finrank_eq_one ⟨v, hmem⟩ (fun h => h0 (congrArg Subtype.val h)) fun w => ?_
  have hwω := lWeightPart_le_weightSpace hB (ω := ω) (fun i => rfl) w.2
  rw [← lowerWeight_zero (C := C) (q := q) ω,
    hv.mem_negWeight hB hC hq hvω (IsSimpleModule.span_singleton_eq_top _ h0) 0] at hwω
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (negWeight_zero_le v hwω)
  exact ⟨c, Subtype.ext hc⟩

omit hC hq in
/-- Isomorphic modules have ℓ-weight spaces of the same dimensions. -/
theorem finrank_lWeightPart_eq (e : V ≃ₗ[borel C q] W) (Φ : I → PowerSeries ℂ) :
    finrank ℂ (lWeightPart hB V Φ) = finrank ℂ (lWeightPart hB W Φ) := by
  have : (lWeightPart hB V Φ).map (e.restrictScalars ℂ).toLinearMap = lWeightPart hB W Φ := by
    refine le_antisymm ?_ fun w hw => ⟨e.symm w, map_mem_lWeightPart e.symm.toLinearMap hw,
      e.apply_symm_apply w⟩
    rintro _ ⟨v, hv, rfl⟩
    exact map_mem_lWeightPart e.toLinearMap hv
  rw [← this]
  exact (LinearEquiv.finrank_map_eq _ _).symm

open scoped ModuleCat in
/-- The ℓ-weight dimensions of `L(Ψ)`, zero when there is none in category `O`. -/
noncomputable def simpleDim (Ψ Φ : I → PowerSeries ℂ) : ℕ :=
  if h : ∃ L : ModuleCat.{0} (borel C q),
      Borel.IsCategoryO C q L ∧ Borel.IsSimpleOfLWeight C q L Ψ then
    finrank ℂ (lWeightPart hB h.choose Φ)
  else 0

omit hB hC hq in
open scoped ModuleCat in
/-- A simple module of category `O` is isomorphic to an object of the category of modules. -/
theorem exists_object_of_simple (hO : Borel.IsCategoryO C q V) {Ψ : I → PowerSeries ℂ}
    (hV : Borel.IsSimpleOfLWeight C q V Ψ) :
    ∃ L : ModuleCat.{0} (borel C q),
      Borel.IsCategoryO C q L ∧ Borel.IsSimpleOfLWeight C q L Ψ := by
  suffices h : ∀ (L : ModuleCat.{0} (borel C q)) (_ : V ≃ₗ[borel C q] L),
      ∃ L : ModuleCat.{0} (borel C q),
        Borel.IsCategoryO C q L ∧ Borel.IsSimpleOfLWeight C q L Ψ from
    h (ModuleCat.of (borel C q) V) (LinearEquiv.refl _ _)
  exact fun L e => ⟨L, isCategoryO_of_surjective hO e.toLinearMap e.surjective,
    isSimpleOfLWeight_of_linearEquiv hV e⟩

open scoped ModuleCat in
/-- It is that of any simple module of category `O` of highest ℓ-weight `Ψ`. -/
theorem simpleDim_eq (hO : Borel.IsCategoryO C q V) {Ψ : I → PowerSeries ℂ}
    (hV : Borel.IsSimpleOfLWeight C q V Ψ) (Φ : I → PowerSeries ℂ) :
    simpleDim hB Ψ Φ = finrank ℂ (lWeightPart hB V Φ) := by
  have h := exists_object_of_simple hO hV
  rw [simpleDim, dif_pos h]
  obtain ⟨w, hw0, hw⟩ := exists_isHighestVector h.choose_spec.2
  obtain ⟨v, hv0, hv⟩ := exists_isHighestVector hV
  have := hV.1
  have := h.choose_spec.2.1
  obtain ⟨f⟩ := nonempty_linearEquiv_of_simple hB hC hq hw hv hw0 hv0
  exact finrank_lWeightPart_eq hB f Φ

open scoped ModuleCat in
/-- The dimensions of the simples are triangular. -/
theorem exists_of_simpleDim_ne_zero {Ψ Φ : I → PowerSeries ℂ} (h : simpleDim hB Ψ Φ ≠ 0)
    {χ ω : I → ℂˣ} (hω : ∀ i, (ω i : ℂ) = PowerSeries.constantCoeff (Ψ i))
    (hχ : ∀ i, (χ i : ℂ) = PowerSeries.constantCoeff (Φ i)) :
    ∃ β : I → ℕ, χ = lowerWeight C q ω β ∧ (β = 0 → Φ = Ψ) := by
  rw [simpleDim] at h
  split_ifs at h with hex
  · obtain ⟨v, hv0, hv⟩ := exists_isHighestVector hex.choose_spec.2
    have := hex.choose_spec.2.1
    refine lWeightPart_simple hB hC hq hv hv0 hω hχ fun hbot => h ?_
    rw [hbot, finrank_bot]
  · exact absurd rfl h

open scoped ModuleCat in
/-- The dimension of the top of a simple is one. -/
theorem simpleDim_self {Ψ : I → PowerSeries ℂ}
    (h : ∃ L : ModuleCat.{0} (borel C q),
      Borel.IsCategoryO C q L ∧ Borel.IsSimpleOfLWeight C q L Ψ) :
    simpleDim hB Ψ Ψ = 1 := by
  obtain ⟨L, hO, hL⟩ := h
  obtain ⟨v, hv0, hv⟩ := exists_isHighestVector hL
  have := hL.1
  rw [simpleDim_eq hB hC hq hO hL, finrank_lWeightPart_self hB hC hq hv hv0]

omit hB in
/-- Finitely many weights above a weight occur in an object of category `O`. -/
theorem exists_finset_above (hV : Borel.IsCategoryO C q V) (ω : I → ℂˣ) :
    ∃ T : Finset (I → ℂˣ), ∀ χ, IsAbove C q ω χ → Borel.weightSpace C q V χ ≠ ⊥ → χ ∈ T := by
  obtain ⟨-, -, S, hS⟩ := hV
  have hfin : ∀ t, {χ | IsAbove C q ω χ ∧ ∃ n, χ = lowerWeight C q t n}.Finite := fun t => by
    rcases Set.eq_empty_or_nonempty {χ | IsAbove C q ω χ ∧ ∃ n, χ = lowerWeight C q t n}
      with h | ⟨χ₀, hχ₀, n₀, hn₀⟩
    · rw [h]; exact Set.finite_empty
    obtain ⟨N, hN⟩ := IsAbove.trans hχ₀ hn₀
    refine ((Set.finite_Iic N).image fun n => lowerWeight C q t n).subset ?_
    rintro χ ⟨⟨γ, hγ⟩, n, rfl⟩
    refine ⟨n, ?_, rfl⟩
    have : n + γ = N := lowerWeight_injective hC hq t
      (by rw [lowerWeight_add, ← hN]; exact hγ.symm)
    rw [Set.mem_Iic, ← this]
    exact le_self_add
  refine ⟨S.biUnion fun t => (hfin t).toFinset, fun χ hχ hne => ?_⟩
  obtain ⟨t, ht, n, hn⟩ := hS χ hne
  rw [← lowerWeight_eq_prod] at hn
  exact Finset.mem_biUnion.2 ⟨t, ht, (hfin t).mem_toFinset.2 ⟨hχ, n, hn⟩⟩

omit hC hq in
/-- A series without an invertible constant term is no highest ℓ-weight. -/
theorem seriesMultiplicity_eq_zero {Φ : I → PowerSeries ℂ}
    (h : ∃ i, PowerSeries.constantCoeff (Φ i) = 0) : seriesMultiplicity C q V Φ = 0 := by
  rw [seriesMultiplicity, ENat.iSup_eq_zero]
  intro s
  rw [Nat.cast_eq_zero, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro r hr
  obtain ⟨v, hv0, hv⟩ := exists_isHighestVector hr
  obtain ⟨i, hi⟩ := h
  exact hv.constantCoeff_ne_zero hB hv0 i hi

omit hC hq in
/-- Without the weight of the constant terms there is no step `L(Φ)`. -/
theorem seriesMultiplicity_eq_zero_of_weightSpace (hV : Borel.IsCategoryO C q V)
    {Φ : I → PowerSeries ℂ} {χ : I → ℂˣ}
    (hχ : ∀ i, (χ i : ℂ) = PowerSeries.constantCoeff (Φ i))
    (h : Borel.weightSpace C q V χ = ⊥) : seriesMultiplicity C q V Φ = 0 := by
  rw [seriesMultiplicity, ENat.iSup_eq_zero]
  intro s
  rw [Nat.cast_eq_zero, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro r hr
  obtain ⟨v, hv0, hv⟩ := exists_isHighestVector hr
  have hB' := isCategoryO_of_injective hV (s r.succ).subtype (Submodule.injective_subtype _)
  have hmem := hv.mem_weightSpace hB hχ
  rw [← map_weightSpace_eq hB'.1 _ (Submodule.mkQ_surjective _) χ] at hmem
  obtain ⟨u, hu, hu'⟩ := hmem
  refine hv0 ?_
  have : (u : V) = 0 := (Submodule.mem_bot ℂ).1
    (h ▸ (mem_weightSpace_iff_map (s r.succ).subtype (Submodule.injective_subtype _)).1 hu)
  rw [← hu', show u = 0 from Subtype.ext this, map_zero]

open scoped ModuleCat in
/-- **Decomposition above a weight.** -/
theorem exists_decomposition (hV : Borel.IsCategoryO C q V) {ω : I → ℂˣ}
    {T : Finset (I → ℂˣ)}
    (hT : ∀ χ, IsAbove C q ω χ → Borel.weightSpace C q V χ ≠ ⊥ → χ ∈ T) :
    ∃ c : (I → PowerSeries ℂ) →₀ ℕ,
      (∀ Ψ ∈ c.support, IsAboveSeries C q ω Ψ ∧ ∃ L : ModuleCat.{0} (borel C q),
        Borel.IsCategoryO C q L ∧ Borel.IsSimpleOfLWeight C q L Ψ) ∧
      ∀ Φ, IsAboveSeries C q ω Φ →
        finrank ℂ (lWeightPart hB V Φ) = c.sum (fun Ψ n => n * simpleDim hB Ψ Φ) ∧
        seriesMultiplicity C q V Φ = c Φ := by
  induction hn : ∑ χ ∈ T, finrank ℂ (Borel.weightSpace C q V χ) using Nat.strong_induction_on
    generalizing V with
  | _ N ih =>
  subst hn
  by_cases hnone : ∀ χ, IsAbove C q ω χ → Borel.weightSpace C q V χ = ⊥
  · refine ⟨0, by simp, fun Φ hΦ => ?_⟩
    obtain ⟨χ, hχ, habove⟩ := hΦ
    refine ⟨?_, by simp [seriesMultiplicity_eq_zero_of_weightSpace hB hV hχ (hnone χ habove)]⟩
    rw [show lWeightPart hB V Φ = ⊥ from
      le_bot_iff.1 (hnone χ habove ▸ lWeightPart_le_weightSpace hB hχ), finrank_bot]
    simp
  push Not at hnone
  -- a highest vector of a largest weight above `ω`
  obtain ⟨μ, ⟨β, hβ⟩, hμ, hmax⟩ : ∃ μ, IsAbove C q ω μ ∧ Borel.weightSpace C q V μ ≠ ⊥ ∧
      ∀ p, Borel.weightSpace C q V (μ * rootShift C q (Pi.single p 1)) = ⊥ := by
    set T' := T.filter fun χ => IsAbove C q ω χ ∧ Borel.weightSpace C q V χ ≠ ⊥
    obtain ⟨χ₀, h1, h2⟩ := hnone
    set ht : (I → ℂˣ) → ℕ := fun χ => if h : IsAbove C q ω χ then ∑ i, h.choose i else 0
    obtain ⟨μ, hμT, hmax⟩ := T'.exists_max_image ht
      ⟨χ₀, Finset.mem_filter.2 ⟨hT χ₀ h1 h2, h1, h2⟩⟩
    obtain ⟨-, hab, hne⟩ := Finset.mem_filter.1 hμT
    refine ⟨μ, hab, hne, fun p => ?_⟩
    by_contra hp
    have hup : lowerWeight C q (μ * rootShift C q (Pi.single p 1)) (hab.choose + Pi.single p 1) =
        ω := by
      have e : (Pi.single p 1 : I → ℤ) + -(fun i => ((hab.choose + Pi.single p 1 : I → ℕ) i : ℤ)) =
          -fun i => (hab.choose i : ℤ) := funext fun i => by
        rcases eq_or_ne i p with rfl | h <;> simp [*]
      rw [lowerWeight, mul_assoc, ← rootShift_add, e]
      exact hab.choose_spec.symm
    have hab' : IsAbove C q ω (μ * rootShift C q (Pi.single p 1)) := ⟨_, hup.symm⟩
    have hle := hmax _ (Finset.mem_filter.2 ⟨hT _ hab' hp, hab', hp⟩)
    have heq : hab'.choose = hab.choose + Pi.single p 1 :=
      lowerWeight_injective hC hq _ (hab'.choose_spec.symm.trans hup.symm)
    simp only [ht, dif_pos hab', dif_pos hab, heq, height_add, height_single] at hle
    omega
  have := hV.2.1 μ
  obtain ⟨v, hv, hv0, hev⟩ := exists_common_eigenvector
    (fun im : I × ℕ => Algebra.lsmul ℂ ℂ V (phiPos hB im.1 im.2))
    (fun a b => (phiPos_commute hB a.1 b.1 a.2 b.2).map _) _ hμ fun im u hu => by
      have h := smul_mem_weightSpace (phiPos_mem_weightPart hB im.1 im.2) hu
      rwa [show rootShift C q (0 : I → ℤ) = 1 from funext fun l => by
        simp [rootShift, C.toWeight_zero], mul_one] at h
  choose a ha using hev
  set Ψ : I → PowerSeries ℂ := fun i => PowerSeries.mk fun m => a (i, m)
  have hhigh : IsHighestVector C q Ψ v := by
    refine ⟨fun p => (Submodule.mem_bot ℂ).1 ?_, fun i m h => ?_⟩
    · rw [← hmax p]
      exact smul_mem_weightSpace (e_mem_weightPart p) hv
    · rw [PowerSeries.coeff_mk]
      exact ha (i, m)
  set M := Submodule.span (borel C q) {v}
  set v' : M := ⟨v, Submodule.mem_span_singleton_self v⟩
  have hv' : IsHighestVector C q Ψ v' :=
    ⟨fun i => Subtype.ext (hhigh.1 i), fun i m h => Subtype.ext (hhigh.2 i m h)⟩
  have hv'ω : v' ∈ Borel.weightSpace C q M μ :=
    (mem_weightSpace_iff_map M.subtype (Submodule.injective_subtype _)).2 hv
  have hgen : Submodule.span (borel C q) {v'} = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ -
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hy
    exact Submodule.mem_span_singleton.2 ⟨b, Subtype.ext hb⟩
  obtain ⟨K, hK, hsimple⟩ := exists_isSimpleModule_quotient hB hC hq hv' hv'ω hgen
    fun h => hv0 (congrArg Subtype.val h)
  have hM : Borel.IsCategoryO C q M :=
    isCategoryO_of_injective hV M.subtype (Submodule.injective_subtype _)
  have hK' : Borel.IsCategoryO C q K :=
    isCategoryO_of_injective hM (Submodule.subtype K) (Submodule.injective_subtype _)
  have hQ : Borel.IsCategoryO C q (V ⧸ M) :=
    isCategoryO_of_surjective hV M.mkQ (Submodule.mkQ_surjective _)
  have hS : Borel.IsCategoryO C q (M ⧸ K) :=
    isCategoryO_of_surjective hM K.mkQ (Submodule.mkQ_surjective _)
  have hu0 : K.mkQ v' ≠ 0 := fun h => hK ((Submodule.Quotient.mk_eq_zero K).1 h)
  have hu : IsHighestVector C q Ψ (K.mkQ v') :=
    ⟨fun i => by rw [← map_smul, hv'.1 i, map_zero], fun i m h => by
      rw [← map_smul, hv'.2 i m h, LinearMap.map_smul_of_tower]⟩
  have hL := isSimpleOfLWeight_of_highest hB hu hu0
  have e1 : ∀ Φ, seriesMultiplicity C q V Φ = seriesMultiplicity C q K Φ +
      seriesMultiplicity C q (M ⧸ K) Φ + seriesMultiplicity C q (V ⧸ M) Φ := fun Φ => by
    rw [seriesMultiplicity_submodule M, seriesMultiplicity_submodule K]
  have e2 : ∀ χ, finrank ℂ (Borel.weightSpace C q V χ) = finrank ℂ (Borel.weightSpace C q K χ) +
      finrank ℂ (Borel.weightSpace C q (M ⧸ K) χ) +
        finrank ℂ (Borel.weightSpace C q (V ⧸ M) χ) := fun χ => by
    rw [finrank_weightSpace_submodule hV M, finrank_weightSpace_submodule hM K]
  have hpos : 1 ≤ ∑ χ ∈ T, finrank ℂ (Borel.weightSpace C q (M ⧸ K) χ) := by
    refine le_trans ?_ (Finset.single_le_sum (fun χ _ => Nat.zero_le _) (hT μ ⟨β, hβ⟩ hμ))
    have := hS.2.1 μ
    exact Submodule.one_le_finrank_iff.2 fun h => hu0 ((Submodule.mem_bot ℂ).1
      (h ▸ (map_weightSpace_eq hM.1 K.mkQ (Submodule.mkQ_surjective _) μ).le ⟨v', hv'ω, rfl⟩))
  have hsum : ∑ χ ∈ T, finrank ℂ (Borel.weightSpace C q K χ) +
      ∑ χ ∈ T, finrank ℂ (Borel.weightSpace C q (M ⧸ K) χ) +
      ∑ χ ∈ T, finrank ℂ (Borel.weightSpace C q (V ⧸ M) χ) =
        ∑ χ ∈ T, finrank ℂ (Borel.weightSpace C q V χ) := by
    simp only [e2, Finset.sum_add_distrib]
  have hTK : ∀ χ, IsAbove C q ω χ → Borel.weightSpace C q K χ ≠ ⊥ → χ ∈ T := fun χ h hne =>
    hT χ h fun h0 => hne (weightSpace_submodule_eq_bot K (weightSpace_submodule_eq_bot M h0))
  have hTQ : ∀ χ, IsAbove C q ω χ → Borel.weightSpace C q (V ⧸ M) χ ≠ ⊥ → χ ∈ T := fun χ h hne =>
    hT χ h fun h0 => hne (weightSpace_quotient_eq_bot hV M h0)
  obtain ⟨cK, hcK, hcK'⟩ := ih _ (by omega) hK' hTK rfl
  obtain ⟨cQ, hcQ, hcQ'⟩ := ih _ (by omega) hQ hTQ rfl
  refine ⟨cK + Finsupp.single Ψ 1 + cQ, fun Φ hΦ => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hΦ) with h | h
    · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
      · exact hcK Φ h
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
        refine ⟨⟨μ, fun i => ?_, β, hβ⟩, ?_⟩
        · refine smul_left_injective ℂ hv0 ?_
          show (μ i : ℂ) • v = PowerSeries.constantCoeff (Ψ i) • v
          rw [← mem_weightSpace.1 hv i, ← phiPos_zero hB,
            ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
          exact ha (i, 0)
        · exact exists_object_of_simple hS hL
    · exact hcQ Φ h
  · have hne : ∀ i, PowerSeries.constantCoeff (Φ i) ≠ 0 := fun i => by
      obtain ⟨χ, hχ, -⟩ := hΦ
      exact hχ i ▸ (χ i).ne_zero
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]),
      Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_single_index (by simp),
      one_mul, ← (hcK' Φ hΦ).1, ← (hcQ' Φ hΦ).1, simpleDim_eq hB hC hq hS hL,
      finrank_lWeightPart_submodule hB hV M hne, finrank_lWeightPart_submodule hB hM K hne]
  · rw [e1, (hcK' Φ hΦ).2, (hcQ' Φ hΦ).2, seriesMultiplicity_of_simple, Finsupp.add_apply,
      Finsupp.add_apply, Nat.cast_add, Nat.cast_add, Finsupp.single_apply]
    have hiff : Borel.IsSimpleOfLWeight C q (M ⧸ K) Φ ↔ Ψ = Φ := by
      refine ⟨fun h => ?_, fun h => h ▸ hL⟩
      obtain ⟨w, hw0, hw⟩ := exists_isHighestVector h
      exact (eq_of_isHighestVector hB hC hq hu hu0 hw hw0).symm
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp

open scoped ModuleCat in
/-- **A linear relation between ℓ-weight dimensions holds between multiplicities.** -/
theorem seriesMultiplicity_eq_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) (M : ι → Type)
    [∀ m, AddCommGroup (M m)] [∀ m, Module ℂ (M m)] [∀ m, Module (borel C q) (M m)]
    [∀ m, IsScalarTower ℂ (borel C q) (M m)] (hV : Borel.IsCategoryO C q V)
    (hM : ∀ m ∈ s, Borel.IsCategoryO C q (M m))
    (h : ∀ Φ : I → PowerSeries ℂ, (∀ i, PowerSeries.constantCoeff (Φ i) ≠ 0) →
      finrank ℂ (lWeightPart hB V Φ) = ∑ m ∈ s, a m * finrank ℂ (lWeightPart hB (M m) Φ))
    (Ψ : I → PowerSeries ℂ) :
    seriesMultiplicity C q V Ψ = ∑ m ∈ s, (a m : ℕ∞) * seriesMultiplicity C q (M m) Ψ := by
  by_cases hΨ : ∀ i, PowerSeries.constantCoeff (Ψ i) ≠ 0
  swap
  · push Not at hΨ
    simp [seriesMultiplicity_eq_zero hB hΨ]
  set ω : I → ℂˣ := fun i => Units.mk0 _ (hΨ i)
  obtain ⟨T, hT⟩ := exists_finset_above hC hq hV ω
  obtain ⟨c, hc, hc'⟩ := exists_decomposition hB hC hq hV hT
  choose! cm hcm hcm' using fun m (hm : m ∈ s) =>
    (exists_finset_above hC hq (hM m hm) ω).elim fun T hT =>
      exists_decomposition hB hC hq (hM m hm) hT
  set g : (I → PowerSeries ℂ) → ℤ := fun Φ => (c Φ : ℤ) - ∑ m ∈ s, (a m : ℤ) * cm m Φ
  set S := c.support ∪ s.biUnion fun m => (cm m).support
  have hsupp : ∀ Φ, g Φ ≠ 0 → Φ ∈ S := fun Φ hg => by
    by_contra hΦ
    simp only [S, Finset.mem_union, Finset.mem_biUnion, Finsupp.mem_support_iff, not_or,
      not_exists, not_and, not_not] at hΦ
    exact hg (by simp only [g, hΦ.1]; simp +contextual [hΦ.2])
  have hS : ∀ Φ ∈ S, IsAboveSeries C q ω Φ ∧ ∃ L : ModuleCat.{0} (borel C q),
      Borel.IsCategoryO C q L ∧ Borel.IsSimpleOfLWeight C q L Φ := fun Φ hΦ => by
    rcases Finset.mem_union.1 hΦ with h | h
    · exact hc Φ h
    · obtain ⟨m, hm, h⟩ := Finset.mem_biUnion.1 h
      exact hcm m hm Φ h
  have hrel : ∀ Φ, IsAboveSeries C q ω Φ →
      ∑ Ψ' ∈ S, g Ψ' * (simpleDim hB Ψ' Φ : ℤ) = 0 := fun Φ hΦ => by
    have hne : ∀ i, PowerSeries.constantCoeff (Φ i) ≠ 0 := fun i => by
      obtain ⟨χ, hχ, -⟩ := hΦ
      exact hχ i ▸ (χ i).ne_zero
    have e : ∀ (f : (I → PowerSeries ℂ) →₀ ℕ), f.support ⊆ S →
        ((f.sum fun Ψ' n => n * simpleDim hB Ψ' Φ : ℕ) : ℤ) =
          ∑ Ψ' ∈ S, (f Ψ' : ℤ) * simpleDim hB Ψ' Φ := fun f hf => by
      rw [Finsupp.sum_of_support_subset f hf _ (by simp)]
      push_cast
      rfl
    have h1 := congrArg (fun n : ℕ => (n : ℤ)) (h Φ hne)
    simp only [(hc' Φ hΦ).1] at h1
    rw [Finset.sum_congr rfl fun m hm => by rw [(hcm' m hm Φ hΦ).1]] at h1
    rw [e c Finset.subset_union_left, Nat.cast_sum] at h1
    replace h1 := h1.trans (Finset.sum_congr rfl fun m hm => by
      rw [Nat.cast_mul, e (cm m) ((Finset.subset_biUnion_of_mem (fun m => (cm m).support) hm).trans
        Finset.subset_union_right)])
    simp only [g, sub_mul, Finset.sum_sub_distrib, h1, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm, sub_self]
  suffices hg : g Ψ = 0 by
    have hab : IsAboveSeries C q ω Ψ := ⟨ω, fun i => rfl, 0, (lowerWeight_zero ω).symm⟩
    rw [(hc' Ψ hab).2, Finset.sum_congr rfl fun m hm => by rw [(hcm' m hm Ψ hab).2]]
    have : c Ψ = ∑ m ∈ s, a m * cm m Ψ := by
      have := sub_eq_zero.1 hg
      exact_mod_cast this
    exact_mod_cast this
  by_contra hg
  set S' := S.filter fun Φ => g Φ ≠ 0
  set ht : (I → PowerSeries ℂ) → ℕ := fun Φ =>
    if h : IsAboveSeries C q ω Φ then ∑ i, h.choose_spec.2.choose i else 0
  obtain ⟨Φ₀, hΦ₀, hmax⟩ := S'.exists_max_image ht
    ⟨Ψ, Finset.mem_filter.2 ⟨hsupp Ψ hg, hg⟩⟩
  obtain ⟨hΦ₀S, hgΦ₀⟩ := Finset.mem_filter.1 hΦ₀
  obtain ⟨hab₀, hex⟩ := hS Φ₀ hΦ₀S
  refine hgΦ₀ ?_
  have h0 := hrel Φ₀ hab₀
  rw [Finset.sum_eq_single Φ₀ (fun Ψ' hΨ' hne => ?_) (fun h => absurd hΦ₀S h),
    simpleDim_self hB hC hq hex, Nat.cast_one, mul_one] at h0
  · exact h0
  by_contra hterm
  obtain ⟨hgΨ', hdim⟩ := mul_ne_zero_iff.1 hterm
  obtain ⟨hab', -⟩ := hS Ψ' hΨ'
  obtain ⟨γ, hγ, hγ0⟩ := exists_of_simpleDim_ne_zero hB hC hq (Nat.cast_ne_zero.1 hdim)
    hab'.choose_spec.1 hab₀.choose_spec.1
  have hγne : γ ≠ 0 := fun h => hne (hγ0 h).symm
  have hadd : γ + hab₀.choose_spec.2.choose = hab'.choose_spec.2.choose := by
    refine lowerWeight_injective hC hq hab'.choose ?_
    rw [← hab'.choose_spec.2.choose_spec, lowerWeight_add, ← hγ]
    exact hab₀.choose_spec.2.choose_spec.symm
  have hle := hmax Ψ' (Finset.mem_filter.2 ⟨hΨ', hgΨ'⟩)
  simp only [ht, dif_pos hab', dif_pos hab₀, ← hadd, height_add] at hle
  exact hγne (funext fun i => by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (γ j)) (Finset.mem_univ i)
    simp only [Pi.zero_apply]
    omega)

end QuantumGroup.QuantumAffine.CategoryO
