import Canon.Lemmas.MainEquivalence.NilpotentCone.SectionReading

/-!
# Functions on the singularities at a point over a field

Let a space `S` of sections pair perfectly and naturally with the deformations over `K ⊕ V[1]` of a
point `σ` over a field `K`.  The maps from the functions on the singularities of a smooth chart to
`K` over a given value of the chart at `σ` are then the elements of `S`, and whether the point of
such a map lies in a support condition depends on the element alone.

## Main definitions and results

* `LanglandsSpectral.ReadsSection`: a map with the pairings of a section.
* `LanglandsSpectral.exists_linearEquiv_readsSection`: the maps are the sections.
* `LanglandsSpectral.ReadsSection.mem_iff_mem`, `LanglandsSpectral.ReadsSection.mem_iff`:
  membership in a support condition depends on the section alone.
* `LanglandsSpectral.ReadsSection.map`: change of fields.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {K : CommAlgCat.{u} k}
  {σ : Y.points _⦋0⦌} {S : Type u} [AddCommGroup S] [Module K S]

/-- The map `φ` from the functions on the singularities of the chart `y` *reads* the section `s` at
the value `h` of the chart: its values on the classes of degree two are the pairings of `s` with
their tests. -/
def ReadsSection (β : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → S →ₗ[K] (Fin m → K))
    {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (h : hoObj y.1.1.1 ⟶ hoObj σ)
    (φ : chartSingularities y →+* K) (s : S) : Prop :=
  ∃ θ : chartFunctions y →ₐ[k] K, dgPoints.IsEvaluationAlong h θ ∧
    φ.comp (algebraMap (chartFunctions y) _) = θ.toRingHom ∧
    ∀ (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) f
      (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
        φ (SymmetricAlgebra.ι _ _ (homClass f)) = β 1 d s 0

variable {β : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → S →ₗ[K] (Fin m → K)}
  (hβ : IsDeformationPairing β) (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
  {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj y.1.1.1 ⟶ hoObj σ}
  {θ : chartFunctions y →ₐ[k] K} (hh : dgPoints.IsEvaluationAlong h θ)

include hβ hT hft hqs hh in
/-- **The maps over a value of a chart are the sections.** -/
theorem exists_linearEquiv_readsSection [Module.IsReflexive K S] :
    ∃ Φ : S ≃ₗ[K] singularityFunctionals (θ : chartFunctions y →+* K),
      ∀ (φ : chartSingularities y →+* K) s, ReadsSection β h φ s ↔
        φ.comp (algebraMap (chartFunctions y) _) = θ.toRingHom ∧
          ∀ ξ, φ (SymmetricAlgebra.ι _ _ ξ) = (Φ s).1 ξ := by
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) := hft y
  refine (FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra Y).app _ y.1)).2).elim fun G => ?_
  refine (exists_linearEquiv_singularityFunctionals G hh hT
    (isSmoothPoint_of_mem_smoothPoints y) (hqs y) hβ).elim fun Φ hΦ => ?_
  refine ⟨Φ, fun φ s => ⟨fun hr => hr.elim fun θ' hr => ?_, fun hr =>
    ⟨θ, hh, hr.1, fun G' f d hd => ?_⟩⟩⟩
  · have := animatedAlgebras.quasicategory k
    have := Y.property.innerFibration
    have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
    have e : θ' = θ := eq_of_isEvaluationAlong hr.1 hh
    subst e
    refine ⟨hr.2.1, fun ξ => (QuotientAddGroup.mk_surjective ξ).elim fun f hf => ?_⟩
    subst hf
    refine (exists_isPushforward_shiftMap G hh (fun _ : Fin 1 => f)
      fun _ => (1 : Fin 1 → K)).elim fun d hd => ?_
    exact (hr.2.2 G f d hd).trans (hΦ s f d hd).symm
  · rw [shiftMap_eq_shiftMap G' G] at hd
    exact (hr.2 _).trans (hΦ s f d hd)

omit hh in
/-- The values of a map on the classes of degree two are the pairings of the section it reads. -/
theorem ReadsSection.apply_eq {φ : chartSingularities y →+* K} {s : S} (hs : ReadsSection β h φ s)
    {θ : chartFunctions y →ₐ[k] K} (hh : dgPoints.IsEvaluationAlong h θ)
    (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) (f)
    (d : ShiftDeformation K (Fin 1 → K) σ)
    (hd : d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K))) :
    φ (SymmetricAlgebra.ι _ _ (homClass f)) = β 1 d s 0 := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  refine hs.elim fun θ' hθ => ?_
  have e : θ' = θ := eq_of_isEvaluationAlong hθ.1 hh
  subst e
  exact hθ.2.2 G f d hd

omit [CharZero k] in
/-- A functional on the classes of degree two extends to the functions on the singularities. -/
theorem exists_ringHom_of_functional {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    {L : Type u} [CommRing L]
    {v : zeroHomology R →+* L} (Λ : singularityFunctionals v) :
    ∃ φ : SingularityRing R →+* L, φ.comp (algebraMap (zeroHomology R) _) = v ∧
      ∀ ξ, φ (SymmetricAlgebra.ι _ _ ξ) = Λ.1 ξ := by
  let : Algebra (zeroHomology R) L := v.toAlgebra
  let l : DegreeTwoClass R →ₗ[zeroHomology R] L :=
    { toFun := Λ.1, map_add' := map_add Λ.1, map_smul' := Λ.2 }
  exact ⟨(SymmetricAlgebra.lift l).toRingHom,
    RingHom.ext fun r => (SymmetricAlgebra.lift l).commutes r,
    fun ξ => SymmetricAlgebra.lift_ι_apply l ξ⟩

include hβ hT hft hqs hh in
/-- Every section is read by a map. -/
theorem exists_readsSection_map [Module.IsReflexive K S] (s : S) :
    ∃ φ : chartSingularities y →+* K,
      φ.comp (algebraMap (chartFunctions y) _) = θ.toRingHom ∧ ReadsSection β h φ s := by
  refine (exists_linearEquiv_readsSection hβ hT hft hqs hh).elim fun Φ hΦ => ?_
  exact (exists_ringHom_of_functional (Φ s)).imp fun φ hφ => ⟨hφ.1, (hΦ φ s).2 hφ⟩

include hβ hT hft hqs hh in
/-- Every map over a value of the chart reads a section. -/
theorem exists_readsSection [Module.IsReflexive K S] [IsDomain K]
    {φ : chartSingularities y →+* K}
    (hφ : φ.comp (algebraMap (chartFunctions y) _) = θ.toRingHom) : ∃ s, ReadsSection β h φ s := by
  refine (exists_linearEquiv_readsSection hβ hT hft hqs hh).elim fun Φ hΦ => ?_
  refine (exists_functionalPoint_eq φ).elim fun Λ hΛ => ?_
  let Λ' : singularityFunctionals (θ : chartFunctions y →+* K) :=
    ⟨Λ.1, fun r ξ => (Λ.2 r ξ).trans (congrArg (· * Λ.1 ξ) (DFunLike.congr_fun hφ r))⟩
  exact (Φ.surjective Λ').imp fun s hs => (hΦ φ s).2
    ⟨hφ, fun ξ => (hΛ.1 ξ).symm.trans (congrArg (fun L => L.1 ξ) hs.symm)⟩

omit [CharZero k] in
/-- Elements with proportional functionals are proportional. -/
theorem eq_smul_of_functionals {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    {v : zeroHomology R →+* K}
    (Φ : S ≃ₗ[K] singularityFunctionals v) {s s' : S} {c : K}
    (h : ∀ ξ, (Φ s').1 ξ = c * (Φ s).1 ξ) : s' = c • s :=
  Φ.injective ((Subtype.ext (AddMonoidHom.ext h) : Φ s' = c • Φ s).trans (map_smul Φ c s).symm)

omit hh in
include hβ hT hft hqs in
/-- Proportional maps over one value of a chart read proportional sections. -/
theorem ReadsSection.eq_smul [Module.IsReflexive K S] {φ φ' : chartSingularities y →+* K} {s s' : S}
    (hs : ReadsSection β h φ s) (hs' : ReadsSection β h φ' s') (c : K)
    (hc : ∀ ξ, φ' (SymmetricAlgebra.ι _ _ ξ) = c * φ (SymmetricAlgebra.ι _ _ ξ)) : s' = c • s := by
  refine hs.elim fun θ hθ => ?_
  refine (exists_linearEquiv_readsSection hβ hT hft hqs hθ.1).elim fun Φ hΦ => ?_
  exact eq_smul_of_functionals Φ fun ξ => (((hΦ φ' s').1 hs').2 ξ).symm.trans
    ((hc ξ).trans (congrArg (c * ·) (((hΦ φ s).1 hs).2 ξ)))

omit hh in
include hβ hT hft hqs in
/-- A map that reads the zero section kills the classes of degree two. -/
theorem ReadsSection.map_ι_eq_zero [Module.IsReflexive K S] {φ : chartSingularities y →+* K}
    (hs : ReadsSection β h φ 0) (ξ) : φ (SymmetricAlgebra.ι _ _ ξ) = 0 := by
  refine hs.elim fun θ hθ => ?_
  refine (exists_linearEquiv_readsSection hβ hT hft hqs hθ.1).elim fun Φ hΦ => ?_
  exact (((hΦ φ 0).1 hs).2 ξ).trans
    (congrArg (fun Λ : singularityFunctionals _ => Λ.1 ξ) (map_zero Φ))

omit [CharZero k] in
/-- A map that agrees with a functional has its point as kernel. -/
theorem ker_eq_functionalPoint {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    {L : Type u} [CommRing L] [IsDomain L]
    {v : zeroHomology R →+* L} {φ : SingularityRing R →+* L}
    (hφ : φ.comp (algebraMap (zeroHomology R) _) = v) {Λ : singularityFunctionals v}
    (hΛ : ∀ ξ, φ (SymmetricAlgebra.ι _ _ ξ) = Λ.1 ξ) {p : PrimeSpectrum (SingularityRing R)}
    (hp : p.asIdeal = RingHom.ker φ) : p = functionalPoint v Λ := by
  subst hφ
  refine (exists_functionalPoint_eq φ).elim fun Λ' h => ?_
  have e : Λ' = Λ := Subtype.ext (AddMonoidHom.ext fun ξ => (h.1 ξ).trans (hΛ ξ))
  exact (PrimeSpectrum.ext hp).trans (h.2.symm.trans (congrArg _ e))

variable {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {a : hoObj w.1.1 ⟶ hoObj σ}
  {η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}

/-- The point `T` of the singularities at `w` has the pairings of the section `s`. -/
def FibreReads (β : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → S →ₗ[K] (Fin m → K))
    (a : hoObj w.1.1 ⟶ hoObj σ)
    (η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K)
    (T : chartFunctionals Y w
      (η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)) (s : S) : Prop :=
  ∀ (c : SmoothChartAt Y w)
    (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) f
    (d : ShiftDeformation K (Fin 1 → K) σ),
    d.IsPushforward (chartClass c a)
      (G.shiftMap (η.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => f)
        fun _ => (1 : Fin 1 → K)) → (T.1 c).1 (homClass f) = β 1 d s 0

include hT hft hqs in
omit hh in
/-- **A map over the value of a chart through `w` is in a support condition** exactly if the point
of the singularities at `w` with the pairings of its section is. -/
theorem ReadsSection.mem_iff_liesInCondition [IsDomain K] {N : SupportCondition Y}
    (ha : dgPoints.IsEvaluationAlong a η) (c : SmoothChartAt Y w) {s : S}
    {T : chartFunctionals Y w
      (η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)}
    (hTs : FibreReads β a η T s) {φ : chartSingularities c.chart →+* K}
    (hs : ReadsSection β (chartClass c a) φ s) {p : PrimeSpectrum (chartSingularities c.chart)}
    (hp : p.asIdeal = RingHom.ker φ) :
    p ∈ N c.chart ↔ LiesInOnCharts Y w
      (η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K) N T := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  refine hs.elim fun θ hθ => ?_
  have e : θ = η.comp (zeroHomologyMap c.map) :=
    eq_of_isEvaluationAlong hθ.1 (isEvaluationAlong_chartClass ha c)
  subst e
  refine (FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).2).elim fun G => ?_
  refine Iff.trans (iff_of_eq (congrArg (· ∈ N c.chart)
    (ker_eq_functionalPoint (v := c.eval _) (Λ := T.1 c) hθ.2.1 (fun ξ => ?_) hp)))
    (liesInCondition_iff_functionalPoint_mem hft hqs _ hT T c).symm
  refine (QuotientAddGroup.mk_surjective ξ).elim fun f hf => ?_
  subst hf
  refine (exists_isPushforward_shiftMap G hθ.1 (fun _ : Fin 1 => f)
    fun _ => (1 : Fin 1 → K)).elim fun d hd => ?_
  exact (hθ.2.2 G f d hd).trans (hTs c G f d hd).symm

include hh in
/-- The value of a chart is a map of a dg point through which the chart passes. -/
theorem exists_smoothChartAt : ∃ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (E : Edge y.1 w) (f : (algebraOf ((dgPoints.algebra Y).app _ y.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w)).1)
    (hE : (algebraEdge f).edge = (dgPoints.algebra Y).app _ E.edge) (a : hoObj w.1.1 ⟶ hoObj σ)
    (η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K),
    dgPoints.IsEvaluationAlong a η ∧ Function.Bijective η ∧
      chartClass (⟨y, E, f, hE⟩ : SmoothChartAt Y w) a = h := by
  refine (exists_dgPoint_of_eval y.1 K θ).elim fun w h₁ => h₁.elim fun E h₁ => h₁.elim fun f h₁ =>
    h₁.elim fun ι h₁ => ?_
  have hθ : θ = ι.toAlgHom.comp (zeroHomologyMap f) := AlgHom.ext fun r => (h₁.2 r).symm
  subst hθ
  exact (exists_comp_eq_of_isEvaluationAlong E h₁.1.symm hh).elim fun a ha =>
    ⟨w, E, f, h₁.1, a, ι.toAlgHom, ha.2, ι.bijective, ha.1⟩

variable {N : SupportCondition Y}

omit hh in
include hβ hT hft hqs in
/-- **Membership in a support condition depends on the section alone.** -/
theorem ReadsSection.mem_iff_mem [Module.IsReflexive K S] [IsDomain K]
    {y' : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h' : hoObj y'.1.1.1 ⟶ hoObj σ} {s : S}
    {φ : chartSingularities y →+* K} {φ' : chartSingularities y' →+* K}
    (hs : ReadsSection β h φ s) (hs' : ReadsSection β h' φ' s)
    {p : PrimeSpectrum (chartSingularities y)} {p' : PrimeSpectrum (chartSingularities y')}
    (hp : p.asIdeal = RingHom.ker φ) (hp' : p'.asIdeal = RingHom.ker φ') :
    p ∈ N y ↔ p' ∈ N y' := by
  refine hs.elim fun θ hθ => ?_
  refine (exists_smoothChartAt hθ.1).elim fun w h₁ => h₁.elim fun E h₁ => h₁.elim fun f h₁ =>
    h₁.elim fun hE h₁ => h₁.elim fun a h₁ => h₁.elim fun η h₁ => ?_
  refine (exists_dgEdge_of_isSmoothPoint hT (isSmoothPoint_of_mem_smoothPoints y') h₁.1 h₁.2.1
    h').elim fun f' h₂ => h₂.elim fun E' h₂ => ?_
  refine (exists_linearEquiv_singularityFibre h₁.1 hT hft hqs ⟨⟨y, E, f, hE⟩⟩ hβ).elim
    fun Φ hΦ => ?_
  exact (ReadsSection.mem_iff_liesInCondition hT hft hqs h₁.1 ⟨y, E, f, hE⟩ (hΦ s)
    ((congrArg (ReadsSection β · φ s) h₁.2.2).mpr hs) hp).trans
      (ReadsSection.mem_iff_liesInCondition hT hft hqs h₁.1 ⟨y', E', f', h₂.1.symm⟩ (hΦ s)
        ((congrArg (ReadsSection β · φ' s) h₂.2).mpr hs') hp').symm

omit hh in
include hβ hT hft hqs in
/-- **Membership in a support condition is read by sections** if it is so at dg points. -/
theorem ReadsSection.mem_iff [Module.IsReflexive K S] [IsDomain K] {nil : S → Prop}
    (hiff : ∀ {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (_ : Nonempty (SmoothChartAt Y w))
      {a : hoObj w.1.1 ⟶ hoObj σ}
      {η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K}
      (_ : dgPoints.IsEvaluationAlong a η) (_ : Function.Bijective η) (s : S)
      (T : chartFunctionals Y w
        (η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)),
      FibreReads β a η T s → (LiesInOnCharts Y w
        (η : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K) N T ↔ nil s))
    {s : S} {φ : chartSingularities y →+* K} (hs : ReadsSection β h φ s)
    {p : PrimeSpectrum (chartSingularities y)} (hp : p.asIdeal = RingHom.ker φ) :
    p ∈ N y ↔ nil s := by
  refine hs.elim fun θ hθ => ?_
  refine (exists_smoothChartAt hθ.1).elim fun w h₁ => h₁.elim fun E h₁ => h₁.elim fun f h₁ =>
    h₁.elim fun hE h₁ => h₁.elim fun a h₁ => h₁.elim fun η h₁ => ?_
  refine (exists_linearEquiv_singularityFibre h₁.1 hT hft hqs ⟨⟨y, E, f, hE⟩⟩ hβ).elim
    fun Φ hΦ => ?_
  exact (ReadsSection.mem_iff_liesInCondition hT hft hqs h₁.1 ⟨y, E, f, hE⟩ (hΦ s)
    ((congrArg (ReadsSection β · φ s) h₁.2.2).mpr hs) hp).trans
      (hiff ⟨⟨y, E, f, hE⟩⟩ h₁.1 h₁.2.1 s (Φ s) (hΦ s))

variable {K' : CommAlgCat.{u} k} {σ' : Y.points _⦋0⦌} {S' : Type u} [AddCommGroup S']
  [Module K' S'] {β' : ∀ m : ℕ, ShiftDeformation K' (Fin m → K') σ' → S' →ₗ[K'] (Fin m → K')}

omit hh in
/-- **Change of fields.** A map reads the image of a section when the pairings agree. -/
theorem ReadsSection.map (hβ' : IsDeformationPairing β') (γ : K →ₐ[k] K') (m : hoObj σ ⟶ hoObj σ')
    (hm : ∀ {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj v.1.1 ⟶ hoObj σ}
      {θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] K},
      dgPoints.IsEvaluationAlong h θ₀ → dgPoints.IsEvaluationAlong (h ≫ m) (γ.comp θ₀))
    {s : S} {s' : S'} (hval : ∀ d d', ShiftDeformation.IsPushforward (x := resolvedDGPoint d.point)
      d' (d.map ≫ m) (resolutionProj _ ≫
        shiftNat γ (coordinatewiseMap γ) (coordinatewiseMap_smul γ) 1) →
      β' 1 d' s' 0 = γ (β 1 d s 0))
    {φ : chartSingularities y →+* K} (hs : ReadsSection β h φ s) :
    ReadsSection β' (h ≫ m) (γ.toRingHom.comp φ) s' := by
  refine hs.elim fun θ hθ => ⟨γ.comp θ, hm hθ.1, RingHom.ext fun r =>
    congrArg γ (DFunLike.congr_fun hθ.2.1 r), fun G f d' hd' => ?_⟩
  refine (exists_isPushforward_shiftMap G hθ.1 (fun _ : Fin 1 => f)
    fun _ => (1 : Fin 1 → K)).elim fun D hD => ?_
  refine (exists_isPushforward (x := resolvedDGPoint D.point) (h := D.map ≫ m)
    (V := Fin 1 → K') (resolutionProj _ ≫
      shiftNat γ (coordinatewiseMap γ) (coordinatewiseMap_smul γ) 1)
    ((congrArg (dgPoints.IsEvaluationAlong (D.map ≫ m)) ?_).mpr (hm D.isEvaluation))).elim
      fun D' hD' => ?_
  · exact CommDGAlgCat.zeroHomology_hom_ext fun z =>
      (shiftBase_toZeroHomology _ z).trans ((fst_extensionMap γ (coordinatewiseMap γ)
        (coordinatewiseMap_smul γ) _).trans
          (congrArg γ (shiftBase_toZeroHomology (resolutionProj _) z).symm))
  have hD'' := isPushforward_trans hD m hD'
  rw [shiftMap_shiftNat] at hD''
  have e : (fun i : Fin 1 => coordinatewiseMap γ ((fun _ => (1 : Fin 1 → K)) i)) =
      fun _ => (1 : Fin 1 → K') := funext fun _ => funext fun _ => map_one γ
  have hr := hβ'.apply_eq_of_rel (rel_of_isPushforward hd'
    ((congrArg (fun v => D'.IsPushforward (h ≫ m)
      (G.shiftMap (γ.comp θ) (fun _ : Fin 1 => f) v)) e).mp hD''))
  exact (congrArg γ (hθ.2.2 G f D hD)).trans ((hval D D' hD').symm.trans
    (congrArg (fun B : S' →ₗ[K'] (Fin 1 → K') => B s' 0) hr.symm))

end LanglandsSpectral

end
