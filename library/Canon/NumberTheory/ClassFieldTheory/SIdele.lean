import Canon.NumberTheory.ClassFieldTheory.IdeleArtinMap
import Canon.NumberTheory.NumberField.SUnits.Basic
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances
import Mathlib.NumberTheory.RamificationInertia.Valuation

noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField

universe u

namespace NumberField

/-- The valuation ring `O_v = {a ∈ K : |a|_v ≤ 1}` at a place `v` for the normalised `|·|_v`;
a subring exactly when `v` is finite.
See more: milne-adt, Notations and Conventions, p. vii, prose.
Catalogue: nt-def-normalized-absolute-value-at-a-place. -/
def Place.integer {K : Type*} [Field K] [NumberField K] (p : Place K) : Set K :=
  {x | p.normalizedAbs x ≤ 1}

/-- The decomposition group `D_w = {σ ∈ Gal(L/K) : w ∘ σ = w}` of an absolute value `w` on `L`
(for `L = K^s` and `w` an extension of a prime `v` of `K`, `D_w ≅ G_{K_v}`).
See more: milne-adt, §0, unnumbered, prose (following Proposition 0.15).
Catalogue: nt-def-decomposition-group-5. -/
def _root_.AbsoluteValue.decompositionGroup (K : Type*) {L : Type*} [Field K] [Field L]
    [Algebra K L] (w : AbsoluteValue L ℝ) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | ∀ x, w (σ x) = w x}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
  inv_mem' {σ} hσ x := by
    simpa only [AlgEquiv.coe_inv, AlgEquiv.apply_symm_apply] using (hσ (σ⁻¹ x)).symm

variable (K : Type u) [Field K] [NumberField K]

/-- `K_S`: the maximal subfield of `K^s` ramified over `K` only at primes in `S ⊇ S_∞` (the
composite of the finite `L ⊆ K^s` unramified at every finite prime `v ∉ S`).
See more: milne-adt, §4, p. 48, prose.
Original citation: Poonen (2017), Rational points on varieties, Example 3.5.56.
See more: Liu, Presentations of Galois groups of maximal extensions with restricted ramification,
arXiv:2005.07329, §2.2; Sharifi, Iwasawa Theory, Definition 1.4.1.
Catalogue: nt-def-maximal-extension-unramified-outside-s-and-g-s. -/
abbrev maximalExtensionRamifiedIn (S : Set (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K (SeparableClosure K) :=
  maximalUnramifiedOutside (SeparableClosure K) K S Set.univ

/-- `G_S = Gal(K_S/K)`, with the Krull topology.
See more: milne-adt, §4, p. 48, prose.
Original citation: Poonen (2017), Rational points on varieties, Example 3.5.56.
See more: Liu, Presentations of Galois groups of maximal extensions with restricted ramification,
arXiv:2005.07329, §2.2; Sharifi, Iwasawa Theory, Definition 1.4.1.
Catalogue: nt-def-maximal-extension-unramified-outside-s-and-g-s. -/
abbrev GaloisGroupRamifiedIn (S : Set (HeightOneSpectrum (𝓞 K))) : Type u :=
  maximalExtensionRamifiedIn K S ≃ₐ[K] maximalExtensionRamifiedIn K S

/-- `S_F`: the finite primes of an extension `F` of `K` lying over a prime in `S`.
See more: milne-adt, §4, p. 48, prose.
Original citation: Poonen (2017), Rational points on varieties, Example 3.5.56.
See more: Stacks Project, chapter brauer; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-maximal-extension-unramified-outside-s-and-g-s. -/
def primesAbove {K : Type u} [Field K] [NumberField K] (F : Type*) [Field F] [NumberField F]
    [Algebra K F] (S : Set (HeightOneSpectrum (𝓞 K))) : Set (HeightOneSpectrum (𝓞 F)) :=
  {w | ∃ v ∈ S, w.asIdeal.LiesOver v.asIdeal}

/-- `P`: the primes `ℓ` with `ℓ^∞ ∣ [K_S : K]`, i.e. `ℓ^n ∣ [L : K]` for some finite
`L ⊆ K_S`, for every `n`.
See more: milne-adt, §4, pp. 48-49, prose.
Catalogue: nt-def-the-set-of-primes-p-for-the-pair-k-s. -/
def primesDividingDegreeRamifiedIn (S : Set (HeightOneSpectrum (𝓞 K))) : Set ℕ :=
  {ℓ | ℓ.Prime ∧ ∀ n : ℕ, ∃ L : IntermediateField K (SeparableClosure K),
    L ≤ maximalExtensionRamifiedIn K S ∧ FiniteDimensional K L ∧
      ℓ ^ n ∣ Module.finrank K L}

namespace IdeleGroup

variable {K}

/-- `J_{K,S} = {(a_w) ∈ J_K : a_w = 1 for w ∉ S}` (`S ⊇ S_∞`),
`≅ ∏'_{w ∈ S} (K_w^×, O_w^×)`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-def-s-id-le-group-j-f-s. -/
def sIdeles (S : Set (HeightOneSpectrum (𝓞 K))) : Subgroup (IdeleGroup K) where
  carrier := {a | ∀ v ∉ S, a.2.1 v = 1}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb v hv := by
    change a.2.1 v * b.2.1 v = 1
    rw [ha v hv, hb v hv, one_mul]
  inv_mem' {a} ha v hv := by
    change (a.2.1 v)⁻¹ = 1
    rw [ha v hv, inv_one]

/-- `U_{K,S} = {(a_w) : a_w ∈ O_w^× for w ∉ S, a_w = 1 for w ∈ S}` (`S ⊇ S_∞`),
`≅ ∏_{w ∉ S} O_w^×`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-def-u-f-s-id-les-integral-and-trivial-outside-s. -/
def sUnitIdeles (S : Set (HeightOneSpectrum (𝓞 K))) : Subgroup (IdeleGroup K) where
  carrier := {a | (∀ w, a.1 w = 1) ∧ (∀ v ∈ S, a.2.1 v = 1) ∧
    ∀ v ∉ S, a.2.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units}
  one_mem' := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => one_mem _⟩
  mul_mem' {a b} ha hb := ⟨fun w => by change a.1 w * b.1 w = 1; rw [ha.1, hb.1, one_mul],
    fun v hv => by change a.2.1 v * b.2.1 v = 1; rw [ha.2.1 v hv, hb.2.1 v hv, one_mul],
    fun v hv => mul_mem (ha.2.2 v hv) (hb.2.2 v hv)⟩
  inv_mem' {a} ha := ⟨fun w => by change (a.1 w)⁻¹ = 1; rw [ha.1, inv_one],
    fun v hv => by change (a.2.1 v)⁻¹ = 1; rw [ha.2.1 v hv, inv_one],
    fun v hv => inv_mem (ha.2.2 v hv)⟩

open Classical in
/-- The projection `J_K → J_{K,S}`, `(a_w) ↦ (a_w)_{w ∈ S}` (`1` at the finite `w ∉ S`).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-def-s-id-le-group-j-f-s. -/
def sProj (S : Set (HeightOneSpectrum (𝓞 K))) : IdeleGroup K →* sIdeles S :=
  MonoidHom.mk' (fun a => ⟨(a.1, ⟨fun v => if v ∈ S then a.2.1 v else 1,
      a.2.2.mono fun v hv => by dsimp only; split_ifs; exacts [hv, one_mem _]⟩),
    fun v hv => if_neg hv⟩)
    fun a b => Subtype.ext <| Prod.ext rfl <| Subtype.ext <| funext fun v => by
      change (if v ∈ S then a.2.1 v * b.2.1 v else 1) =
        (if v ∈ S then a.2.1 v else 1) * (if v ∈ S then b.2.1 v else 1)
      by_cases hv : v ∈ S <;> simp only [hv, ↓reduceIte, mul_one]

/-- `E_{K,S} → J_{K,S}`, an `S`-unit `a` to `(a)_{w ∈ S}` (the diagonal of
`∏'_{w ∈ S} K_w^×`).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-def-s-id-le-class-group-c-f-s. -/
def sUnitEmbedding (S : Set (HeightOneSpectrum (𝓞 K))) : S.unit K →* sIdeles S :=
  (sProj S).comp ((principal K).comp (S.unit K).subtype)

/-- `b ∈ J_L` is the image of `a ∈ J_F` under `J_F → J_L`: `b_w = a_v` in `L_w ⊇ F_v` for
`w | v` (completion of `F → L`; uniformly continuous, `uniformContinuous_algebraMap_liesOver`).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def IsImage {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (a : IdeleGroup F) (b : IdeleGroup L) : Prop :=
  (∀ (v : InfinitePlace F) (w : InfinitePlace L) [w.LiesOver v],
    (b.1 w : w.Completion) = NumberField.LiesOver.completionMap (a.1 v : v.Completion)) ∧
  ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)),
    w.asIdeal.LiesOver v.asIdeal →
    (b.2.1 w : w.adicCompletion L) = (adicCompletion.equiv L w).symm
      (UniformSpace.Completion.map (algebraMap (WithVal (v.valuation F)) (WithVal (w.valuation L)))
        (adicCompletion.equiv F v (a.2.1 v)))

section Map

variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

/-- An infinite place lies over its restriction.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance liesOver_comap (w : InfinitePlace L) : w.LiesOver (w.comap (algebraMap F L)) :=
  ⟨AbsoluteValue.ext fun x => (InfinitePlace.comap_apply w (algebraMap F L) x).symm⟩

/-- A finite prime lies over its contraction.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance liesOver_under (w : HeightOneSpectrum (𝓞 L)) :
    w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal :=
  ⟨rfl⟩

/-- `O_v → O_w`, the restriction of `F_v → L_w` for a finite prime `w | v`: it carries `O_v` into
`O_w` (`O_v` is the closure of the dense `𝓞_F`, and `|x|_w = |x|_v^e` on `F`).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def adicCompletionIntegersMap (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] : v.adicCompletionIntegers F →+* w.adicCompletionIntegers L :=
  (adicCompletionMap v w).restrict _ _ fun x hx => by
    have hcont : Continuous (adicCompletionMap v w) :=
      (adicCompletion.continuous_ofCompletion (K := L) (v := w)).comp <|
        UniformSpace.Completion.continuous_map.comp
          (adicCompletion.continuous_toCompletion (K := F) (v := v))
    have hO : IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
      Valued.isOpen_integer _
    have hC : IsClosed
        (adicCompletionMap v w ⁻¹' (w.adicCompletionIntegers L : Set (w.adicCompletion L))) :=
      (Valued.isClosed_integer _).preimage hcont
    have hsub := (denseRange_algebraMap (R := 𝓞 F) (K := F) v).open_subset_closure_inter hO hx
    refine closure_minimal ?_ hC hsub
    rintro _ ⟨hk, k, rfl⟩
    change Valued.v ((k : F) : v.adicCompletion F) ≤ 1 at hk
    show Valued.v (adicCompletionMap v w (k : v.adicCompletion F)) ≤ 1
    have hcoe :
        adicCompletionMap v w (k : v.adicCompletion F) =
          (algebraMap F L k : w.adicCompletion L) := by
      simp only [adicCompletionMap, RingHom.coe_comp, Function.comp_apply,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, adicCompletion.equiv_apply]
      rw [UniformSpace.Completion.mapRingHom_coe]
      rfl
    rw [valuedAdicCompletion_eq_valuation'] at hk
    rw [hcoe, valuedAdicCompletion_eq_valuation', ← valuation_liesOver L v w]
    exact pow_le_one' hk _

variable (F L) in
/-- The idèle map `J_F → J_L`, `(a_v)_v ↦ (a_{w|_F})_w` through the completions `F_v → L_w`
(finitely many `w` lie over each `v`, and `F_v → L_w` carries `O_v^×` into `O_w^×`,
`adicCompletionIntegersMap`).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def map : IdeleGroup F →* IdeleGroup L where
  toFun a := (fun w => Units.map
      (LiesOver.completionMap (v := w.comap (algebraMap F L)) (w := w) :
        (w.comap (algebraMap F L)).Completion →* w.Completion) (a.1 _),
    ⟨fun w => Units.map (adicCompletionMap (w.under (𝓞 F)) w :
        (w.under (𝓞 F)).adicCompletion F →* w.adicCompletion L) (a.2.1 (w.under (𝓞 F))), by
      have hfin (v : HeightOneSpectrum (𝓞 F)) :
          Finite ((fun w : HeightOneSpectrum (𝓞 L) => w.under (𝓞 F)) ⁻¹' {v}) := by
        have := v.isMaximal
        exact Finite.of_injective
          (fun w => (⟨w.1.asIdeal, w.1.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal w.2).symm⟩⟩ :
            v.asIdeal.primesOver (𝓞 L)))
          fun _ _ h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
      exact ((Filter.Tendsto.cofinite_of_finite_preimage_singleton hfin).eventually a.2.2).mono
        fun w hw => ⟨(adicCompletionIntegersMap _ w ⟨_, hw.1⟩).2,
          (adicCompletionIntegersMap _ w ⟨_, hw.2⟩).2⟩⟩)
  map_one' := Prod.ext (funext fun _ => map_one _) (Subtype.ext (funext fun _ => map_one _))
  map_mul' _ _ :=
    Prod.ext (funext fun _ => map_mul _ _ _) (Subtype.ext (funext fun _ => map_mul _ _ _))

end Map

/-- The idèle map `J_F → J_L` along a field map `φ : F → L`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def mapOfRingHom {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
    (φ : F →+* L) : IdeleGroup F →* IdeleGroup L :=
  letI := φ.toAlgebra
  map F L

/-- The idèle maps `φ_* : J_F → J_L` along ring maps `φ : F → L` of number fields (one universe),
with the functor laws: `φ_* = id` when `φ` is the identity, and `ψ_* ∘ φ_* = (ψ ∘ φ)_*`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
structure Functoriality where
  /-- `φ ↦ φ_*`. -/
  map : ∀ {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L],
    (F →+* L) → IdeleGroup F →* IdeleGroup L
  /-- `φ_* = id` when `φ` is the identity. -/
  map_id : ∀ {E : Type u} [Field E] [NumberField E] (φ : E →+* E), (∀ x, φ x = x) →
    ∀ a : IdeleGroup E, map φ a = a
  /-- `ψ_* (φ_* a) = (ψ ∘ φ)_* a` along `F → G → H`. -/
  map_comp : ∀ {F G H : Type u} [Field F] [NumberField F] [Field G] [NumberField G] [Field H]
    [NumberField H] (φ : F →+* G) (ψ : G →+* H) (a : IdeleGroup F),
    map ψ (map φ a) = map (ψ.comp φ) a

/-- The idèle maps `mapOfRingHom` with their functor laws, stated and proved once here (the
completions at each place compose, and the completion of the identity is the identity); the
directed system and the `G_S`-action read the laws from this value.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def functoriality : Functoriality.{u} where
  map := mapOfRingHom
  map_id := by
    intro E _ _ φ hE a
    let _ := φ.toAlgebra
    let _ : Algebra (𝓞 E) (𝓞 E) := inst_ringOfIntegersAlgebra E E
    have hid {α : Type u} [UniformSpace α] {f : α → α} (hf : ∀ y, f y = y)
        (y : UniformSpace.Completion α) : UniformSpace.Completion.map f y = y := by
      rw [show f = id from funext hf, UniformSpace.Completion.map_id]
      rfl
    obtain ⟨hinf, hfin⟩ : IdeleGroup.IsImage a (IdeleGroup.map E E a) := by
      refine ⟨fun v w _ => ?_, fun v w hvw => ?_⟩
      · obtain rfl : w.comap (algebraMap E E) = v := InfinitePlace.LiesOver.comap_eq w v
        rfl
      · obtain rfl : v = w.under (𝓞 E) := HeightOneSpectrum.ext hvw.over
        change adicCompletionMap (w.under (𝓞 E)) w
          (a.2.1 (w.under (𝓞 E)) : (w.under (𝓞 E)).adicCompletion E) = _
        simp only [adicCompletionMap, RingHom.coe_comp, Function.comp_apply,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
          UniformSpace.Completion.mapRingHom_apply]
    show IdeleGroup.map E E a = a
    refine Prod.ext (funext fun w => Units.ext ?_) (Subtype.ext (funext fun v => Units.ext ?_))
    · have : w.LiesOver w := ⟨AbsoluteValue.ext fun x => congrArg (⇑w) (hE x)⟩
      rw [hinf w w]
      simp only [LiesOver.completionMap, RingHom.coe_comp, Function.comp_apply,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Isometry.mapRingHom,
        UniformSpace.Completion.mapRingHom_apply]
      rw [hid ?_]
      · exact (InfinitePlace.Completion.equiv w).symm_apply_apply _
      · intro x
        exact WithAbs.ofAbs_injective _ (hE x.ofAbs)
    · rw [hfin v v ⟨?_⟩]
      · rw [hid ?_]
        · exact (adicCompletion.equiv E v).symm_apply_apply _
        · intro x
          exact WithVal.ofVal_injective _ (hE x.ofVal)
      · refine le_antisymm (fun x hx => Ideal.mem_comap.2 ?_) (fun x hx => ?_)
        · convert hx using 1
          exact Subtype.ext (hE x)
        · have := Ideal.mem_comap.1 hx
          convert this using 1
          exact (Subtype.ext (hE x)).symm
  map_comp := by
    intro F G H _ _ _ _ _ _ φ ψ a
    let _ := φ.toAlgebra
    let _ := ψ.toAlgebra
    let _ : Algebra F H := (ψ.comp φ).toAlgebra
    have : IsScalarTower F G H := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hmi : ∀ {F' L' : Type u} [Field F'] [NumberField F'] [Field L'] [NumberField L']
        [Algebra F' L'] (a : IdeleGroup F') (w : InfinitePlace L'),
        ((IdeleGroup.map F' L' a).1 w : w.Completion) =
          LiesOver.completionMap (v := w.comap (algebraMap F' L')) (w := w)
            (a.1 (w.comap (algebraMap F' L')) : (w.comap (algebraMap F' L')).Completion) :=
      fun _ _ => rfl
    have hmf : ∀ {F' L' : Type u} [Field F'] [NumberField F'] [Field L'] [NumberField L']
        [Algebra F' L'] (a : IdeleGroup F') (w : HeightOneSpectrum (𝓞 L')),
        ((IdeleGroup.map F' L' a).2.1 w : w.adicCompletion L') =
          adicCompletionMap (w.under (𝓞 F')) w
            (a.2.1 (w.under (𝓞 F')) : (w.under (𝓞 F')).adicCompletion F') :=
      fun _ _ => rfl
    show IdeleGroup.map G H (IdeleGroup.map F G a) = IdeleGroup.map F H a
    refine Prod.ext (funext fun u => Units.ext ?_) (Subtype.ext (funext fun u => Units.ext ?_))
    · rw [hmi, hmi, hmi]
      have hv : (u.comap (algebraMap G H)).comap (algebraMap F G) =
          u.comap (algebraMap F H) := by
        rw [← InfinitePlace.comap_comp, ← IsScalarTower.algebraMap_eq]
      have : u.LiesOver ((u.comap (algebraMap G H)).comap (algebraMap F G)) :=
        hv ▸ IdeleGroup.liesOver_comap u
      have hc {v : InfinitePlace F} {w : InfinitePlace G} [w.LiesOver v] [u.LiesOver w]
          [u.LiesOver v] (x : v.Completion) :
          LiesOver.completionMap (v := w) (w := u) (LiesOver.completionMap (v := v) (w := w) x) =
            LiesOver.completionMap (v := v) (w := u) x := by
        simp only [LiesOver.completionMap, RingHom.coe_comp, Function.comp_apply,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply,
          Isometry.mapRingHom, UniformSpace.Completion.mapRingHom_apply]
        rw [← Function.comp_apply (f := UniformSpace.Completion.map _),
          UniformSpace.Completion.map_comp
            (InfinitePlace.LiesOver.isometry_algebraMap u w).uniformContinuous
            (InfinitePlace.LiesOver.isometry_algebraMap w v).uniformContinuous]
        congr 3
      have hcongr {v v' : InfinitePlace F} (h : v = v') [u.LiesOver v] [u.LiesOver v']
          (x : ∀ v : InfinitePlace F, v.Completion) :
          LiesOver.completionMap (v := v) (w := u) (x v) =
            LiesOver.completionMap (v := v') (w := u) (x v') := by
        subst h
        rfl
      rw [hc]
      exact hcongr hv (fun v => (a.1 v : v.Completion))
    · rw [hmf, hmf, hmf]
      have hv : (u.under (𝓞 G)).under (𝓞 F) = u.under (𝓞 F) := by
        refine HeightOneSpectrum.ext ?_
        show Ideal.comap _ (Ideal.comap _ u.asIdeal) = Ideal.comap _ u.asIdeal
        rw [Ideal.comap_comap]
        congr 1
      have : u.asIdeal.LiesOver ((u.under (𝓞 G)).under (𝓞 F)).asIdeal :=
        hv ▸ IdeleGroup.liesOver_under u
      have hc {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 G)}
          [w.asIdeal.LiesOver v.asIdeal] [u.asIdeal.LiesOver w.asIdeal]
          [u.asIdeal.LiesOver v.asIdeal] (x : v.adicCompletion F) :
          adicCompletionMap w u (adicCompletionMap v w x) = adicCompletionMap v u x := by
        simp only [adicCompletionMap, RingHom.coe_comp, Function.comp_apply,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply,
          UniformSpace.Completion.mapRingHom_apply]
        rw [← Function.comp_apply (f := UniformSpace.Completion.map _),
          UniformSpace.Completion.map_comp (uniformContinuous_algebraMap_liesOver G H w u)
            (uniformContinuous_algebraMap_liesOver F G v w)]
        congr 3
      have hcongr {v v' : HeightOneSpectrum (𝓞 F)} (h : v = v')
          [u.asIdeal.LiesOver v.asIdeal] [u.asIdeal.LiesOver v'.asIdeal]
          (x : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F) :
          adicCompletionMap v u (x v) = adicCompletionMap v' u (x v') := by
        subst h
        rfl
      rw [hc]
      exact hcongr hv (fun v => (a.2.1 v : v.adicCompletion F))

end IdeleGroup

/-- `C_{K,S} = J_{K,S} / E_{K,S}`, the `S`-idèle class group (quotient topology).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-def-s-id-le-class-group-c-f-s. -/
abbrev SIdeleClassGroup (S : Set (HeightOneSpectrum (𝓞 K))) : Type u :=
  IdeleGroup.sIdeles S ⧸ (IdeleGroup.sUnitEmbedding S).range

/-- `C_S(K) = C_K / U_{K,S}`, `U_{K,S}` mapped into `C_K = J_K / K^×` (quotient topology).
See more: milne-adt, §4, p. 49, prose, before Lemma 4.1.
Catalogue: nt-def-c-s-f-c-f-u-f-s. -/
abbrev SIdeleClassQuotient (S : Set (HeightOneSpectrum (𝓞 K))) : Type u :=
  IdeleClassGroup K ⧸ (IdeleGroup.sUnitIdeles S).map (QuotientGroup.mk' _)

/-- `D_K`, the identity component of `C_K`.
See more: milne-adt, §4, p. 51, prose, before Lemma 4.5.
Catalogue: nt-def-identity-components-d-s-f-and-d-f. -/
def IdeleClassGroup.identityComponent : Set (IdeleClassGroup K) := connectedComponent 1

/-- `D_S(K)`, the identity component of `C_S(K)`.
See more: milne-adt, §4, p. 51, prose, before Lemma 4.5.
Catalogue: nt-def-identity-components-d-s-f-and-d-f. -/
def SIdeleClassQuotient.identityComponent (S : Set (HeightOneSpectrum (𝓞 K))) :
    Set (SIdeleClassQuotient K S) := connectedComponent 1

/-- The finite subextensions `F` of `K_S / K` (inside `K^s`), the index of the limits.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def FiniteSubext (S : Set (HeightOneSpectrum (𝓞 K))) : Type u :=
  {F : IntermediateField K (SeparableClosure K) //
    F ≤ maximalExtensionRamifiedIn K S ∧ FiniteDimensional K F}

variable {K} {S : Set (HeightOneSpectrum (𝓞 K))}

/-- A finite subextension of `K_S` is a number field.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance (F : FiniteSubext K S) : NumberField F.1 :=
  haveI := F.2.2; NumberField.of_module_finite K F.1

variable (K S)

/-- `R_S = lim_→ R_{F,S} = ⋃_F R_{F,S_F} ⊆ K^s` over finite `F ⊆ K_S`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def sIntegersLimit : Subring (SeparableClosure K) :=
  ⨆ F : FiniteSubext K S, ((primesAbove F.1 S).integer F.1).toSubring.map F.1.val.toRingHom

/-- `E_S = lim_→ E_{F,S} = ⋃_F E_{F,S_F} ⊆ (K^s)^×` over finite `F ⊆ K_S`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def sUnitsLimit : Subgroup (SeparableClosure K)ˣ :=
  ⨆ F : FiniteSubext K S,
    ((primesAbove F.1 S).unit F.1).map (Units.map (F.1.val : F.1 →* SeparableClosure K))

/-- `lim_→ J_F` over finite `F ⊆ K_S`: a group with injective maps `ι_F : J_F → J`, jointly
surjective, with `ι_F a = ι_{F'} b` when `b` is the image of `a` (transitions are injective, so
this is the direct limit).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
structure IdeleDirectLimit where
  /-- The limit group. -/
  carrier : Type u
  /-- Its group structure. -/
  [commGroup : CommGroup carrier]
  /-- `ι_F : J_F → lim_→ J_F`. -/
  ι (F : FiniteSubext K S) : IdeleGroup F.1 →* carrier
  /-- Each `ι_F` is injective. -/
  injective (F : FiniteSubext K S) : Function.Injective (ι F)
  /-- `ι_{F'} b = ι_F a` when `b` is the image of `a` under `J_F → J_{F'}`. -/
  compat (F F' : FiniteSubext K S) (h : F.1 ≤ F'.1) (a : IdeleGroup F.1) (b : IdeleGroup F'.1) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IdeleGroup.IsImage a b → ι F' b = ι F a
  /-- Every element comes from some `J_F`. -/
  exists_eq (x : carrier) : ∃ F a, ι F a = x

attribute [instance] IdeleDirectLimit.commGroup

namespace IdeleDirectLimit

variable {K S} (J : IdeleDirectLimit K S)

/-- `J_S = lim_→ J_{F,S} = ⋃_F ι_F(J_{F,S_F})`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def sIdeles : Subgroup J.carrier :=
  ⨆ F : FiniteSubext K S, (IdeleGroup.sIdeles (primesAbove F.1 S)).map (J.ι F)

/-- `U_S = lim_→ U_{F,S} = ⋃_F ι_F(U_{F,S_F})`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def sUnitIdeles : Subgroup J.carrier :=
  ⨆ F : FiniteSubext K S, (IdeleGroup.sUnitIdeles (primesAbove F.1 S)).map (J.ι F)

/-- `E_S ⊆ J_S`: the union of the images of the `E_{F,S} ⊆ J_{F,S}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def sUnits : Subgroup J.carrier :=
  ⨆ F : FiniteSubext K S, (IdeleGroup.sUnitEmbedding (primesAbove F.1 S)).range.map
    ((J.ι F).comp (IdeleGroup.sIdeles (primesAbove F.1 S)).subtype)

/-- `C_S = lim_→ C_{F,S} = J_S / E_S` (direct limits are exact).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
abbrev SIdeleClassGroup : Type u := J.sIdeles ⧸ J.sUnits.subgroupOf J.sIdeles

end IdeleDirectLimit

/-- The finite subextensions of `K_S`, ordered by inclusion.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance : Preorder (FiniteSubext K S) := Preorder.lift fun F => F.1

/-- Two finite subextensions of `K_S` lie in their compositum.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance : IsDirected (FiniteSubext K S) (· ≤ ·) := ⟨fun F F' => by
  have := F.2.2
  have := F'.2.2
  exact ⟨⟨F.1 ⊔ F'.1, sup_le F.2.1 F'.2.1, inferInstance⟩, le_sup_left (a := F.1) (b := F'.1),
    le_sup_right (a := F.1) (b := F'.1)⟩⟩

/-- `K` itself is a finite subextension of `K_S`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance : Nonempty (FiniteSubext K S) := ⟨⟨⊥, bot_le, inferInstance⟩⟩

/-- The transition map `J_F → J_{F'}` for `F ⊆ F'` (completions of the inclusion).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def ideleTransition (F F' : FiniteSubext K S) (h : F ≤ F') : IdeleGroup F.1 →* IdeleGroup F'.1 :=
  IdeleGroup.mapOfRingHom (IntermediateField.inclusion h).toRingHom

/-- The `J_F` with the transition maps form a directed system: the transition of `F ⊆ F` is the
identity, and the transitions compose along `F ⊆ G ⊆ H` (the laws of
`IdeleGroup.functoriality`).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance : DirectedSystem (fun F : FiniteSubext K S => IdeleGroup F.1)
    (ideleTransition K S · · ·) where
  map_self _ x :=
    IdeleGroup.functoriality.map_id (IntermediateField.inclusion le_rfl).toRingHom (fun _ => rfl) x
  map_map {_ _ _} hij hjk x :=
    IdeleGroup.functoriality.map_comp (IntermediateField.inclusion hij).toRingHom
      (IntermediateField.inclusion hjk).toRingHom x

/-- `J = lim_→ J_F` over the finite `F ⊆ K_S`: Mathlib's `DirectLimit` along the transitions.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
abbrev IdeleLimit : Type u :=
  DirectLimit (fun F : FiniteSubext K S => IdeleGroup F.1) (ideleTransition K S)

namespace IdeleLimit

variable {K S}

/-- `ι_F : J_F → J`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def of (F : FiniteSubext K S) : IdeleGroup F.1 →* IdeleLimit K S where
  toFun a := ⟦⟨F, a⟩⟧
  map_one' := (DirectLimit.one_def F).symm
  map_mul' a b := by rw [DirectLimit.mul_def]

end IdeleLimit

/-- `J = lim_→ J_F` as an `IdeleDirectLimit`: the constructed limit with `ι_F` canonical (the
transitions are injective, since every place of `F` extends to `F'`, and `IsImage a b` forces
`b` to be the image of `a`).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
abbrev ideleDirectLimit : IdeleDirectLimit K S where
  carrier := IdeleLimit K S
  ι := IdeleLimit.of
  injective := DirectLimit.mk_injective (ideleTransition K S) fun _ _ _ => by
    have hinj : ∀ {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L]
        (φ : F →+* L), Function.Injective (IdeleGroup.mapOfRingHom φ) := by
      intro F L _ _ _ _ φ
      let _ := φ.toAlgebra
      have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
      refine (injective_iff_map_eq_one _).2 fun a ha => ?_
      refine Prod.ext (funext fun v => ?_) (Subtype.ext (funext fun v => ?_))
      · obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := L) v
        have := congrArg (fun b : IdeleGroup L => (b.1 w : w.Completion)) ha
        change LiesOver.completionMap (v := w.comap (algebraMap F L)) (w := w)
          (a.1 (w.comap (algebraMap F L)) : (w.comap (algebraMap F L)).Completion) = _ at this
        exact Units.ext ((LiesOver.completionMap (v := w.comap (algebraMap F L))
          (w := w)).injective (this.trans (map_one _).symm))
      · have := v.isMaximal
        obtain ⟨P, hPm, hP⟩ :=
          Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
        obtain ⟨w, rfl⟩ : ∃ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 F) = v :=
          ⟨⟨P, hPm.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,
            HeightOneSpectrum.ext hP.over.symm⟩
        have := congrArg (fun b : IdeleGroup L => (b.2.1 w : w.adicCompletion L)) ha
        change adicCompletionMap (w.under (𝓞 F)) w
          (a.2.1 (w.under (𝓞 F)) : (w.under (𝓞 F)).adicCompletion F) = _ at this
        exact Units.ext ((adicCompletionMap (w.under (𝓞 F)) w).injective
          (this.trans (map_one _).symm))
    exact hinj _
  compat F F' h a b := by
    have himg : ∀ {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L]
        (φ : F →+* L) (a : IdeleGroup F) (b : IdeleGroup L),
        (letI := φ.toAlgebra; IdeleGroup.IsImage a b) → b = IdeleGroup.mapOfRingHom φ a := by
      intro F L _ _ _ _ φ a b hab
      let _ := φ.toAlgebra
      have h' : IdeleGroup.IsImage a (IdeleGroup.map F L a) := by
        refine ⟨fun v w _ => ?_, fun v w hvw => ?_⟩
        · obtain rfl : w.comap (algebraMap F L) = v := InfinitePlace.LiesOver.comap_eq w v
          rfl
        · obtain rfl : v = w.under (𝓞 F) := HeightOneSpectrum.ext hvw.over
          change adicCompletionMap (w.under (𝓞 F)) w
            (a.2.1 (w.under (𝓞 F)) : (w.under (𝓞 F)).adicCompletion F) = _
          simp only [adicCompletionMap, RingHom.coe_comp, Function.comp_apply,
            RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
            UniformSpace.Completion.mapRingHom_apply]
      refine Prod.ext (funext fun w => Units.ext ?_) (Subtype.ext (funext fun w => Units.ext ?_))
      · exact (hab.1 (w.comap (algebraMap F L)) w).trans (h'.1 _ w).symm
      · exact (hab.2 (w.under (𝓞 F)) w ⟨rfl⟩).trans (h'.2 _ w ⟨rfl⟩).symm
    intro hab
    show (⟦⟨F', b⟩⟧ : IdeleLimit K S) = ⟦⟨F, a⟩⟧
    rw [himg _ a b hab]
    exact DirectLimit.mk_apply (f := ideleTransition K S) F F' a h
  exists_eq x := by
    obtain ⟨F, a, rfl⟩ := DirectLimit.exists_eq_mk _ x
    exact ⟨F, a, rfl⟩

variable {K S}

namespace FiniteSubext

set_option genSizeOfSpec false in
/-- Milne's transition maps of `lim_→ J_{F,S}`, `lim_→ U_{F,S}` and `lim_→ E_{F,S}` along a
`K`-embedding `φ : F → L` of finite subextensions of `K_S`: `J_{F,S_F} → J_{L,S_L}` and
`U_{F,S_F} → U_{L,S_L}` are restrictions of `φ_*`, `E_{F,S_F} → E_{L,S_L}` is `φ` on `S`-units
(`φ_*` extends it along `E_{F,S_F} → J_{F,S_F}`), and `R_{F,S_F} → R_{L,S_L}` is `φ` on
`S`-integers.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
structure Restriction {F L : FiniteSubext K S} (φ : F.1 →ₐ[K] L.1) where
  /-- `J_{F,S_F} → J_{L,S_L}`. -/
  sIdeles : IdeleGroup.sIdeles (primesAbove F.1 S) →* IdeleGroup.sIdeles (primesAbove L.1 S)
  /-- `J_{F,S_F} → J_{L,S_L}` is `φ_*`. -/
  coe_sIdeles (a : IdeleGroup.sIdeles (primesAbove F.1 S)) :
    (sIdeles a : IdeleGroup L.1) = IdeleGroup.mapOfRingHom φ.toRingHom a
  /-- `U_{F,S_F} → U_{L,S_L}`. -/
  sUnitIdeles :
    IdeleGroup.sUnitIdeles (primesAbove F.1 S) →* IdeleGroup.sUnitIdeles (primesAbove L.1 S)
  /-- `U_{F,S_F} → U_{L,S_L}` is `φ_*`. -/
  coe_sUnitIdeles (a : IdeleGroup.sUnitIdeles (primesAbove F.1 S)) :
    (sUnitIdeles a : IdeleGroup L.1) = IdeleGroup.mapOfRingHom φ.toRingHom a
  /-- `E_{F,S_F} → E_{L,S_L}`. -/
  sUnits : (primesAbove F.1 S).unit F.1 →* (primesAbove L.1 S).unit L.1
  /-- `E_{F,S_F} → E_{L,S_L}` is `φ`. -/
  coe_sUnits (x : (primesAbove F.1 S).unit F.1) :
    (sUnits x : L.1ˣ) = Units.map φ.toRingHom.toMonoidHom (x : F.1ˣ)
  /-- `φ_*` sends `(a)_{w ∈ S_F}` to `(φ a)_{w ∈ S_L}`. -/
  map_sUnitEmbedding (x : (primesAbove F.1 S).unit F.1) :
    IdeleGroup.mapOfRingHom φ.toRingHom
        (IdeleGroup.sUnitEmbedding (primesAbove F.1 S) x : IdeleGroup F.1) =
      IdeleGroup.sUnitEmbedding (primesAbove L.1 S) (sUnits x)
  /-- `R_{F,S_F} → R_{L,S_L}`. -/
  sIntegers : (primesAbove F.1 S).integer F.1 →+* (primesAbove L.1 S).integer L.1
  /-- `R_{F,S_F} → R_{L,S_L}` is `φ`. -/
  coe_sIntegers (x : (primesAbove F.1 S).integer F.1) : (sIntegers x : L.1) = φ (x : F.1)

/-- The restriction maps along `φ : F → L`. A prime `w` of `L` lies in `S_L` exactly when
`w ∩ 𝓞_F` lies in `S_F`, and `F_v → L_w` carries `O_v^×` into `O_w^×`
(`IdeleGroup.adicCompletionIntegersMap`).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def restriction {F L : FiniteSubext K S} (φ : F.1 →ₐ[K] L.1) : Restriction φ :=
  have hS : ∀ {E E' : Type u} [Field E] [NumberField E] [Field E'] [NumberField E']
      [Algebra K E] [Algebra K E'] [Algebra E E'] [IsScalarTower K E E']
      (w : HeightOneSpectrum (𝓞 E')), w.under (𝓞 E) ∈ primesAbove E S ↔ w ∈ primesAbove E' S := by
    intro E E' _ _ _ _ _ _ _ _ w
    have h : (w.under (𝓞 E)).asIdeal.under (𝓞 K) = w.asIdeal.under (𝓞 K) := by
      show Ideal.comap _ (Ideal.comap _ w.asIdeal) = Ideal.comap _ w.asIdeal
      rw [Ideal.comap_comap]
      congr 1
      ext x
      exact (IsScalarTower.algebraMap_apply K E E' (x : K)).symm
    exact ⟨fun ⟨v, hv, hlo⟩ => ⟨v, hv, ⟨hlo.over.trans h⟩⟩,
      fun ⟨v, hv, hlo⟩ => ⟨v, hv, ⟨hlo.over.trans h.symm⟩⟩⟩
  have hunit : ∀ {E E' : Type u} [Field E] [NumberField E] [Field E'] [NumberField E']
      [Algebra K E] [Algebra K E'] (ψ : E →+* E')
      (hψ : ∀ r : K, ψ (algebraMap K E r) = algebraMap K E' r) (x : Eˣ)
      (hx : x ∈ (primesAbove E S).unit E),
      Units.map ψ.toMonoidHom x ∈ (primesAbove E' S).unit E' := by
    intro E E' _ _ _ _ _ _ ψ hψ x hx
    let _ := ψ.toAlgebra
    have : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun r => (hψ r).symm
    intro w hw
    rw [Units.coe_map, show ψ.toMonoidHom (x : E) = algebraMap E E' x from rfl,
      ← valuation_liesOver E' (w.under (𝓞 E)) w, hx _ fun h => hw ((hS w).1 h), one_pow]
  have hint : ∀ {E E' : Type u} [Field E] [NumberField E] [Field E'] [NumberField E']
      [Algebra K E] [Algebra K E'] (ψ : E →+* E')
      (hψ : ∀ r : K, ψ (algebraMap K E r) = algebraMap K E' r) (x : E)
      (hx : x ∈ (primesAbove E S).integer E), ψ x ∈ (primesAbove E' S).integer E' := by
    intro E E' _ _ _ _ _ _ ψ hψ x hx
    let _ := ψ.toAlgebra
    have : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun r => (hψ r).symm
    intro w hw
    rw [show ψ x = algebraMap E E' x from rfl, ← valuation_liesOver E' (w.under (𝓞 E)) w]
    exact pow_le_one' (hx _ fun h => hw ((hS w).1 h)) _
  have hJ : ∀ {E E' : Type u} [Field E] [NumberField E] [Field E'] [NumberField E']
      [Algebra K E] [Algebra K E'] (ψ : E →+* E')
      (hψ : ∀ r : K, ψ (algebraMap K E r) = algebraMap K E' r) (a : IdeleGroup E)
      (ha : a ∈ IdeleGroup.sIdeles (primesAbove E S)),
      IdeleGroup.mapOfRingHom ψ a ∈ IdeleGroup.sIdeles (primesAbove E' S) := by
    intro E E' _ _ _ _ _ _ ψ hψ a ha
    let _ := ψ.toAlgebra
    have : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun r => (hψ r).symm
    intro w hw
    show Units.map _ (a.2.1 (w.under (𝓞 E))) = 1
    rw [ha _ fun h => hw ((hS w).1 h), map_one]
  have hU : ∀ {E E' : Type u} [Field E] [NumberField E] [Field E'] [NumberField E']
      [Algebra K E] [Algebra K E'] (ψ : E →+* E')
      (hψ : ∀ r : K, ψ (algebraMap K E r) = algebraMap K E' r) (a : IdeleGroup E)
      (ha : a ∈ IdeleGroup.sUnitIdeles (primesAbove E S)),
      IdeleGroup.mapOfRingHom ψ a ∈ IdeleGroup.sUnitIdeles (primesAbove E' S) := by
    intro E E' _ _ _ _ _ _ ψ hψ a ha
    let _ := ψ.toAlgebra
    have : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun r => (hψ r).symm
    refine ⟨fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · show Units.map _ (a.1 _) = 1
      rw [ha.1, map_one]
    · show Units.map _ (a.2.1 (w.under (𝓞 E))) = 1
      rw [ha.2.1 _ ((hS w).2 hw), map_one]
    · have h := ha.2.2 _ fun h => hw ((hS w).1 h)
      exact ⟨(IdeleGroup.adicCompletionIntegersMap _ w ⟨_, h.1⟩).2,
        (IdeleGroup.adicCompletionIntegersMap _ w ⟨_, h.2⟩).2⟩
  have hemb : ∀ {E E' : Type u} [Field E] [NumberField E] [Field E'] [NumberField E']
      [Algebra K E] [Algebra K E'] (ψ : E →+* E')
      (hψ : ∀ r : K, ψ (algebraMap K E r) = algebraMap K E' r) (x : (primesAbove E S).unit E)
      (hx : Units.map ψ.toMonoidHom x ∈ (primesAbove E' S).unit E'),
      IdeleGroup.mapOfRingHom ψ (IdeleGroup.sUnitEmbedding (primesAbove E S) x) =
        (IdeleGroup.sUnitEmbedding (primesAbove E' S) ⟨_, hx⟩ : IdeleGroup E') := by
    intro E E' _ _ _ _ _ _ ψ hψ x hx
    classical
    let _ := ψ.toAlgebra
    have : IsScalarTower K E E' := IsScalarTower.of_algebraMap_eq fun r => (hψ r).symm
    have hmi (a : IdeleGroup E) (w : InfinitePlace E') :
        ((IdeleGroup.map E E' a).1 w : w.Completion) =
          LiesOver.completionMap (v := w.comap (algebraMap E E')) (w := w)
            (a.1 (w.comap (algebraMap E E')) : (w.comap (algebraMap E E')).Completion) := rfl
    have hmf (a : IdeleGroup E) (w : HeightOneSpectrum (𝓞 E')) :
        ((IdeleGroup.map E E' a).2.1 w : w.adicCompletion E') =
          adicCompletionMap (w.under (𝓞 E)) w
            (a.2.1 (w.under (𝓞 E)) : (w.under (𝓞 E)).adicCompletion E) := rfl
    have hei : ∀ {E : Type u} [Field E] [NumberField E] (T : Set (HeightOneSpectrum (𝓞 E)))
        (y : T.unit E) (w : InfinitePlace E),
        ((IdeleGroup.sUnitEmbedding T y : IdeleGroup E).1 w : w.Completion) =
          algebraMap E w.Completion ((y : Eˣ) : E) := fun _ _ _ => rfl
    have hef : ∀ {E : Type u} [Field E] [NumberField E] (T : Set (HeightOneSpectrum (𝓞 E)))
        (y : T.unit E) (v : HeightOneSpectrum (𝓞 E)),
        ((IdeleGroup.sUnitEmbedding T y : IdeleGroup E).2.1 v : v.adicCompletion E) =
          if v ∈ T then (((y : Eˣ) : E) : v.adicCompletion E) else 1 := by
      intro E _ _ T y v
      by_cases hv : v ∈ T
      · rw [if_pos hv]
        exact congrArg Units.val (if_pos hv)
      · rw [if_neg hv]
        exact congrArg Units.val (if_neg hv)
    show IdeleGroup.map E E' _ = _
    refine Prod.ext (funext fun w => Units.ext ?_) (Subtype.ext (funext fun w => Units.ext ?_))
    · rw [hmi, hei, hei, Units.coe_map]
      have h : algebraMap E (w.comap (algebraMap E E')).Completion ((x : Eˣ) : E) =
          ((WithAbs.toAbs (w.comap (algebraMap E E')).1 ((x : Eˣ) : E) : WithAbs _) :
            (w.comap (algebraMap E E')).Completion) := rfl
      rw [h, LiesOver.completionMap_coe]
      rfl
    · rw [hmf, hef, hef, Units.coe_map]
      by_cases hw : w ∈ primesAbove E' S
      · rw [if_pos ((hS w).2 hw), if_pos hw]
        simp only [adicCompletionMap, RingHom.coe_comp, Function.comp_apply,
          RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, adicCompletion.equiv_apply]
        rw [UniformSpace.Completion.mapRingHom_coe]
        rfl
      · rw [if_neg fun h => hw ((hS w).1 h), if_neg hw, map_one]
  { sIdeles := ((IdeleGroup.mapOfRingHom φ.toRingHom).domRestrict
        (IdeleGroup.sIdeles (primesAbove F.1 S))).codRestrict
        (IdeleGroup.sIdeles (primesAbove L.1 S)) fun a => hJ φ.toRingHom φ.commutes a.1 a.2
    coe_sIdeles _ := rfl
    sUnitIdeles := ((IdeleGroup.mapOfRingHom φ.toRingHom).domRestrict
        (IdeleGroup.sUnitIdeles (primesAbove F.1 S))).codRestrict
        (IdeleGroup.sUnitIdeles (primesAbove L.1 S)) fun a => hU φ.toRingHom φ.commutes a.1 a.2
    coe_sUnitIdeles _ := rfl
    sUnits := ((Units.map φ.toRingHom.toMonoidHom).domRestrict
        ((primesAbove F.1 S).unit F.1)).codRestrict ((primesAbove L.1 S).unit L.1) fun x =>
      hunit φ.toRingHom φ.commutes x.1 x.2
    coe_sUnits _ := rfl
    map_sUnitEmbedding x := hemb φ.toRingHom φ.commutes x (hunit φ.toRingHom φ.commutes x.1 x.2)
    sIntegers := φ.toRingHom.restrict ((primesAbove F.1 S).integer F.1)
        ((primesAbove L.1 S).integer L.1) fun x hx => hint φ.toRingHom φ.commutes x hx
    coe_sIntegers _ := rfl }

end FiniteSubext

/-- `σ ∈ G_S` as a `K`-embedding `K_S → K^s`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def galoisEmbedding (σ : GaloisGroupRamifiedIn K S) :
    maximalExtensionRamifiedIn K S →ₐ[K] SeparableClosure K :=
  (maximalExtensionRamifiedIn K S).val.comp σ.toAlgHom

namespace FiniteSubext

/-- `σ|_F : F → K^s`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def galoisMap (σ : GaloisGroupRamifiedIn K S) (F : FiniteSubext K S) :
    F.1 →ₐ[K] SeparableClosure K :=
  (galoisEmbedding σ).comp (IntermediateField.inclusion F.2.1)

/-- `σ|_F : F → σF`, onto its image.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def galoisRestrict (σ : GaloisGroupRamifiedIn K S) (F : FiniteSubext K S) :
    F.1 →ₐ[K] (galoisMap σ F).fieldRange where
  toFun x := ⟨galoisMap σ F x, AlgHom.mem_fieldRange.2 ⟨x, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)
  commutes' r := Subtype.ext ((galoisMap σ F).commutes r)

/-- `σF ⊆ K_S`, a finite subextension.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def galoisImage (σ : GaloisGroupRamifiedIn K S) (F : FiniteSubext K S) : FiniteSubext K S :=
  ⟨(galoisMap σ F).fieldRange, fun _ hy => by
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact (σ (IntermediateField.inclusion F.2.1 x)).2,
    haveI := F.2.2
    Module.Finite.of_surjective (galoisRestrict σ F).toLinearMap fun y => by
      obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
      exact ⟨x, Subtype.ext hx⟩⟩

/-- `σ|_F : F → σF` as a ring map.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def galoisRingHom (σ : GaloisGroupRamifiedIn K S) (F : FiniteSubext K S) :
    F.1 →+* (galoisImage σ F).1 :=
  (galoisRestrict σ F).toRingHom

end FiniteSubext

open FiniteSubext

namespace IdeleLimit

/-- `σ_* : J_F → J_{σF}`, the idèle map of `σ|_F`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def galoisIdele (σ : GaloisGroupRamifiedIn K S) (F : FiniteSubext K S) :
    IdeleGroup F.1 →* IdeleGroup (galoisImage σ F).1 :=
  IdeleGroup.mapOfRingHom (galoisRingHom σ F)

/-- `σ_*` on `J`, `σ • ι_F a = ι_{σF}(σ_* a)`: well defined because the idèle maps compose
(`IdeleGroup.functoriality`) and `ι_{F'} ∘ φ_* = ι_F ∘ ψ_*` when `F ⊆ F'` and `φ`, `ψ` agree in
`K^s`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def galoisSMulHom (σ : GaloisGroupRamifiedIn K S) : IdeleLimit K S →* IdeleLimit K S :=
  have hle {F F' : FiniteSubext K S} (h : F ≤ F') {E : Type u} [Field E] [NumberField E]
      (φ : E →+* F.1) (φ' : E →+* F'.1) (hφ : ∀ x, (φ' x : SeparableClosure K) = φ x)
      (a : IdeleGroup E) :
      of F' (IdeleGroup.mapOfRingHom φ' a) = of F (IdeleGroup.mapOfRingHom φ a) :=
    (congrArg (fun ψ => of F' (IdeleGroup.mapOfRingHom ψ a))
      (RingHom.ext fun x => Subtype.ext (hφ x) :
        φ' = (IntermediateField.inclusion (h : F.1 ≤ F'.1)).toRingHom.comp φ)).trans <|
      (congrArg (of F') (IdeleGroup.functoriality.map_comp φ _ a)).symm.trans
        (DirectLimit.mk_apply (f := ideleTransition K S) F F' _ h)
  have hσ {F F' : FiniteSubext K S} (h : F ≤ F') : galoisImage σ F ≤ galoisImage σ F' :=
    fun _ hy => by
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact AlgHom.mem_fieldRange.2 ⟨IntermediateField.inclusion h x, rfl⟩
  { toFun := DirectLimit.lift (ideleTransition K S)
      (fun F => ⇑((of (galoisImage σ F)).comp (galoisIdele σ F))) fun F F' h a =>
        ((congrArg (of _) (IdeleGroup.functoriality.map_comp
          (IntermediateField.inclusion (h : F.1 ≤ F'.1)).toRingHom (galoisRingHom σ F') a)).trans
          (hle (hσ h) (galoisRingHom σ F) _ (fun _ => rfl) a)).symm
    map_one' := DirectLimit.lift_one _ _
    map_mul' := DirectLimit.lift_mul _ _ }

/-- `σ ↦ (x ↦ σ • x)` on `J`, a monoid map `G_S → End(J)`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def galoisSMul : GaloisGroupRamifiedIn K S →* Monoid.End (IdeleLimit K S) :=
  have hle {F F' : FiniteSubext K S} (h : F ≤ F') {E : Type u} [Field E] [NumberField E]
      (φ : E →+* F.1) (φ' : E →+* F'.1) (hφ : ∀ x, (φ' x : SeparableClosure K) = φ x)
      (a : IdeleGroup E) :
      of F' (IdeleGroup.mapOfRingHom φ' a) = of F (IdeleGroup.mapOfRingHom φ a) :=
    (congrArg (fun ψ => of F' (IdeleGroup.mapOfRingHom ψ a))
      (RingHom.ext fun x => Subtype.ext (hφ x) :
        φ' = (IntermediateField.inclusion (h : F.1 ≤ F'.1)).toRingHom.comp φ)).trans <|
      (congrArg (of F') (IdeleGroup.functoriality.map_comp φ _ a)).symm.trans
        (DirectLimit.mk_apply (f := ideleTransition K S) F F' _ h)
  have happ (σ : GaloisGroupRamifiedIn K S) (F : FiniteSubext K S) (a : IdeleGroup F.1) :
      galoisSMulHom σ (of F a) = of (galoisImage σ F) (galoisIdele σ F a) := rfl
  { toFun := galoisSMulHom
    map_one' := MonoidHom.ext fun x => DirectLimit.induction _ (fun F a => by
      have h : galoisImage 1 F ≤ F := fun _ hy => by
        obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
        exact x.2
      exact (happ 1 F a).trans <|
        (hle h (galoisRingHom 1 F) (RingHom.id F.1) (fun _ => rfl) a).symm.trans
        (congrArg (of F) (IdeleGroup.functoriality.map_id (RingHom.id F.1) (fun _ => rfl) a))) x
    map_mul' := fun σ τ => MonoidHom.ext fun x => DirectLimit.induction _ (fun F a => by
      have h : galoisImage σ (galoisImage τ F) ≤ galoisImage (σ * τ) F := fun _ hy => by
        obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hy
        obtain ⟨z, hz⟩ := AlgHom.mem_fieldRange.1 y.2
        refine AlgHom.mem_fieldRange.2 ⟨z, congrArg
          (fun t => ((σ t : maximalExtensionRamifiedIn K S) : SeparableClosure K))
          (Subtype.ext hz : τ (IntermediateField.inclusion F.2.1 z) =
            IntermediateField.inclusion (galoisImage τ F).2.1 y)⟩
      exact (happ (σ * τ) F a).trans <|
        (hle h ((galoisRingHom σ (galoisImage τ F)).comp (galoisRingHom τ F))
        (galoisRingHom (σ * τ) F) (fun _ => rfl) a).trans <|
        (congrArg (of _) (IdeleGroup.functoriality.map_comp (galoisRingHom τ F)
          (galoisRingHom σ (galoisImage τ F)) a).symm).trans <|
        (happ σ _ _).symm.trans (congrArg (galoisSMulHom σ) (happ τ F a).symm)) x }

/-- `J` is a `G_S`-module.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance : MulDistribMulAction (GaloisGroupRamifiedIn K S) (IdeleLimit K S) where
  smul σ x := galoisSMul σ x
  one_smul x := DFunLike.congr_fun (map_one galoisSMul) x
  mul_smul σ τ x := DFunLike.congr_fun (map_mul galoisSMul σ τ) x
  smul_mul σ := map_mul (galoisSMul σ)
  smul_one σ := map_one (galoisSMul σ)

/-- `J_S` is a `G_S`-module: `σ_*` carries `J_{F,S_F}` into `J_{σF,S_{σF}}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance : MulDistribMulAction (GaloisGroupRamifiedIn K S) (ideleDirectLimit K S).sIdeles where
  smul σ x := ⟨σ • (x : IdeleLimit K S), by
    obtain ⟨x, hx⟩ := x
    refine Subgroup.iSup_induction
      (fun F : FiniteSubext K S => (IdeleGroup.sIdeles (primesAbove F.1 S)).map (of F))
      (C := fun y => σ • y ∈ (ideleDirectLimit K S).sIdeles) hx ?_ ?_ ?_
    · rintro F _ ⟨a, ha, rfl⟩
      exact Subgroup.mem_iSup_of_mem (galoisImage σ F) ⟨_,
        ((restriction (L := galoisImage σ F) (galoisRestrict σ F)).sIdeles ⟨a, ha⟩).2, rfl⟩
    · rw [MulDistribMulAction.smul_one]
      exact one_mem _
    · intro y z hy hz
      rw [MulDistribMulAction.smul_mul]
      exact mul_mem hy hz⟩
  one_smul x := Subtype.ext (one_smul _ (x : IdeleLimit K S))
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ (x : IdeleLimit K S))
  smul_mul σ x y := Subtype.ext (smul_mul' σ (x : IdeleLimit K S) y)
  smul_one σ := Subtype.ext (MulDistribMulAction.smul_one σ)

/-- `U_S` is a `G_S`-module: `σ_*` carries `U_{F,S_F}` into `U_{σF,S_{σF}}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance : MulDistribMulAction (GaloisGroupRamifiedIn K S)
    (ideleDirectLimit K S).sUnitIdeles where
  smul σ x := ⟨σ • (x : IdeleLimit K S), by
    obtain ⟨x, hx⟩ := x
    refine Subgroup.iSup_induction
      (fun F : FiniteSubext K S => (IdeleGroup.sUnitIdeles (primesAbove F.1 S)).map (of F))
      (C := fun y => σ • y ∈ (ideleDirectLimit K S).sUnitIdeles) hx ?_ ?_ ?_
    · rintro F _ ⟨a, ha, rfl⟩
      exact Subgroup.mem_iSup_of_mem (galoisImage σ F) ⟨_,
        ((restriction (L := galoisImage σ F) (galoisRestrict σ F)).sUnitIdeles ⟨a, ha⟩).2, rfl⟩
    · rw [MulDistribMulAction.smul_one]
      exact one_mem _
    · intro y z hy hz
      rw [MulDistribMulAction.smul_mul]
      exact mul_mem hy hz⟩
  one_smul x := Subtype.ext (one_smul _ (x : IdeleLimit K S))
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ (x : IdeleLimit K S))
  smul_mul σ x y := Subtype.ext (smul_mul' σ (x : IdeleLimit K S) y)
  smul_one σ := Subtype.ext (MulDistribMulAction.smul_one σ)

/-- `E_S ⊆ J_S` is a `G_S`-module: `σ_*` sends `(a)_{w ∈ S_F}` to `(σa)_{w ∈ S_{σF}}`, and
`σ|_F` carries `E_{F,S_F}` into `E_{σF,S_{σF}}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance : MulDistribMulAction (GaloisGroupRamifiedIn K S) (ideleDirectLimit K S).sUnits where
  smul σ x := ⟨σ • (x : IdeleLimit K S), by
    obtain ⟨x, hx⟩ := x
    refine Subgroup.iSup_induction
      (fun F : FiniteSubext K S => (IdeleGroup.sUnitEmbedding (primesAbove F.1 S)).range.map
        ((of F).comp (IdeleGroup.sIdeles (primesAbove F.1 S)).subtype))
      (C := fun y => σ • y ∈ (ideleDirectLimit K S).sUnits) hx ?_ ?_ ?_
    · rintro F _ ⟨_, ⟨u, rfl⟩, rfl⟩
      have r := restriction (L := galoisImage σ F) (galoisRestrict σ F)
      exact Subgroup.mem_iSup_of_mem (galoisImage σ F) ⟨_, ⟨r.sUnits u, rfl⟩,
        (congrArg (of (galoisImage σ F)) (r.map_sUnitEmbedding u)).symm⟩
    · rw [MulDistribMulAction.smul_one]
      exact one_mem _
    · intro y z hy hz
      rw [MulDistribMulAction.smul_mul]
      exact mul_mem hy hz⟩
  one_smul x := Subtype.ext (one_smul _ (x : IdeleLimit K S))
  mul_smul σ τ x := Subtype.ext (mul_smul σ τ (x : IdeleLimit K S))
  smul_mul σ x y := Subtype.ext (smul_mul' σ (x : IdeleLimit K S) y)
  smul_one σ := Subtype.ext (MulDistribMulAction.smul_one σ)

/-- `x ↦ σ • x` on `C_S = J_S / E_S`, induced by the action on `J_S` (which preserves `E_S`).
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def galoisSMulClass (σ : GaloisGroupRamifiedIn K S) :
    (ideleDirectLimit K S).SIdeleClassGroup →* (ideleDirectLimit K S).SIdeleClassGroup :=
  QuotientGroup.map _ _ (MulDistribMulAction.toMonoidHom _ σ) fun _ hx =>
    Subgroup.mem_comap.2 (Subgroup.mem_subgroupOf.2
      (σ • (⟨_, Subgroup.mem_subgroupOf.1 hx⟩ : (ideleDirectLimit K S).sUnits)).2)

/-- `C_S` is a `G_S`-module.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance : MulDistribMulAction (GaloisGroupRamifiedIn K S)
    (ideleDirectLimit K S).SIdeleClassGroup where
  smul σ := galoisSMulClass σ
  one_smul x := QuotientGroup.induction_on x fun y =>
    congrArg ((↑) : _ → (ideleDirectLimit K S).SIdeleClassGroup) (one_smul _ y)
  mul_smul σ τ x := QuotientGroup.induction_on x fun y =>
    congrArg ((↑) : _ → (ideleDirectLimit K S).SIdeleClassGroup) (mul_smul σ τ y)
  smul_mul σ := map_mul (galoisSMulClass σ)
  smul_one σ := map_one (galoisSMulClass σ)

end IdeleLimit

/-- `x ↦ σ x` on `R_S ⊆ K_S`: `R_S` lies in `K_S`, and `σ|_F` carries `R_{F,S_F}` into
`R_{σF,S_{σF}}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def galoisIntegers (σ : GaloisGroupRamifiedIn K S) :
    sIntegersLimit K S →+* sIntegersLimit K S :=
  have hKS : sIntegersLimit K S ≤ (maximalExtensionRamifiedIn K S).toSubalgebra.toSubring :=
    iSup_le fun F => by
      rintro _ ⟨y, -, rfl⟩
      exact F.2.1 y.2
  have hmem (x : SeparableClosure K) (hx : x ∈ sIntegersLimit K S) :
      galoisEmbedding σ ⟨x, hKS hx⟩ ∈ sIntegersLimit K S := by
    have hle : sIntegersLimit K S ≤ ((sIntegersLimit K S).comap
        (galoisEmbedding σ).toRingHom).map (maximalExtensionRamifiedIn K S).val.toRingHom :=
      iSup_le fun F => by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨IntermediateField.inclusion F.2.1 y, ?_, rfl⟩
        have hy' := ((restriction (L := galoisImage σ F) (galoisRestrict σ F)).sIntegers ⟨y, hy⟩).2
        exact (le_iSup (fun F : FiniteSubext K S =>
          ((primesAbove F.1 S).integer F.1).toSubring.map F.1.val.toRingHom) (galoisImage σ F))
          ⟨_, hy', rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle hx
    obtain rfl : y = ⟨x, hKS hx⟩ := Subtype.ext hyx
    exact hy
  { toFun := fun x => ⟨_, hmem x.1 x.2⟩
    map_one' := Subtype.ext <| (congrArg (galoisEmbedding σ) (Subtype.ext rfl)).trans (map_one _)
    map_mul' := fun x y => Subtype.ext <|
      (congrArg (galoisEmbedding σ) (Subtype.ext rfl :
        (⟨x.1 * y.1, hKS (x * y).2⟩ : maximalExtensionRamifiedIn K S) =
          ⟨x.1, hKS x.2⟩ * ⟨y.1, hKS y.2⟩)).trans (map_mul _ _ _)
    map_zero' := Subtype.ext <| (congrArg (galoisEmbedding σ) (Subtype.ext rfl)).trans (map_zero _)
    map_add' := fun x y => Subtype.ext <|
      (congrArg (galoisEmbedding σ) (Subtype.ext rfl :
        (⟨x.1 + y.1, hKS (x + y).2⟩ : maximalExtensionRamifiedIn K S) =
          ⟨x.1, hKS x.2⟩ + ⟨y.1, hKS y.2⟩)).trans (map_add _ _ _) }

/-- `R_S` is a `G_S`-module, `σ` acting through `K_S`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance : MulSemiringAction (GaloisGroupRamifiedIn K S) (sIntegersLimit K S) where
  smul σ x := galoisIntegers σ x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero σ := map_zero (galoisIntegers σ)
  smul_add σ := map_add (galoisIntegers σ)
  smul_one σ := map_one (galoisIntegers σ)
  smul_mul σ := map_mul (galoisIntegers σ)

/-- `x ↦ σ x` on `E_S ⊆ K_S^×`: `σ|_F` carries `E_{F,S_F}` into `E_{σF,S_{σF}}`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
def galoisUnits (σ : GaloisGroupRamifiedIn K S) : sUnitsLimit K S →* sUnitsLimit K S :=
  have hKS : sUnitsLimit K S ≤
      (Units.map ((maximalExtensionRamifiedIn K S).val :
        maximalExtensionRamifiedIn K S →* SeparableClosure K)).range :=
    iSup_le fun F => by
      rintro _ ⟨u, -, rfl⟩
      exact ⟨Units.map
        (IntermediateField.inclusion F.2.1 : F.1 →* maximalExtensionRamifiedIn K S) u,
        Units.ext rfl⟩
  have hval (x : (SeparableClosure K)ˣ) (hx : x ∈ sUnitsLimit K S) :
      (x : SeparableClosure K) ∈ maximalExtensionRamifiedIn K S := by
    obtain ⟨y, rfl⟩ := hKS hx
    exact y.1.2
  let lift (x : sUnitsLimit K S) : (maximalExtensionRamifiedIn K S)ˣ :=
    ⟨⟨x.1, hval _ x.2⟩, ⟨(x.1⁻¹ : (SeparableClosure K)ˣ), hval _ (inv_mem x.2)⟩,
      Subtype.ext x.1.mul_inv, Subtype.ext x.1.inv_mul⟩
  have hmem (x : sUnitsLimit K S) :
      Units.map (galoisEmbedding σ :
        maximalExtensionRamifiedIn K S →* SeparableClosure K) (lift x) ∈ sUnitsLimit K S := by
    have hle : sUnitsLimit K S ≤ ((sUnitsLimit K S).comap
        (Units.map (galoisEmbedding σ :
        maximalExtensionRamifiedIn K S →* SeparableClosure K))).map
          (Units.map ((maximalExtensionRamifiedIn K S).val :
        maximalExtensionRamifiedIn K S →* SeparableClosure K)) :=
      iSup_le fun F => by
        rintro _ ⟨u, hu', rfl⟩
        refine ⟨Units.map
        (IntermediateField.inclusion F.2.1 : F.1 →* maximalExtensionRamifiedIn K S) u, ?_,
          Units.ext rfl⟩
        have hunit := ((restriction (L := galoisImage σ F) (galoisRestrict σ F)).sUnits ⟨u, hu'⟩).2
        exact (le_iSup (fun F : FiniteSubext K S => ((primesAbove F.1 S).unit F.1).map
          (Units.map (F.1.val : F.1 →* SeparableClosure K))) (galoisImage σ F))
          ⟨_, hunit, Units.ext rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle x.2
    obtain rfl : y = lift x := Units.ext (Subtype.ext (congrArg Units.val hyx))
    exact hy
  { toFun := fun x => ⟨_, hmem x⟩
    map_one' := Subtype.ext <| Units.ext <|
      (congrArg (galoisEmbedding σ) (Subtype.ext rfl)).trans (map_one _)
    map_mul' := fun x y => Subtype.ext <| Units.ext <|
      (congrArg (galoisEmbedding σ) (Subtype.ext rfl :
        ((lift (x * y) : maximalExtensionRamifiedIn K S)) = lift x * lift y)).trans
        (map_mul _ _ _) }

/-- `E_S` is a `G_S`-module, `σ` acting through `K_S`.
See more: milne-adt, §4, p. 49, prose.
Catalogue: nt-con-direct-limits-j-s-r-s-e-s-c-s-u-s. -/
instance : MulDistribMulAction (GaloisGroupRamifiedIn K S) (sUnitsLimit K S) where
  smul σ x := galoisUnits σ x
  one_smul _ := Subtype.ext (Units.ext rfl)
  mul_smul _ _ _ := Subtype.ext (Units.ext rfl)
  smul_mul σ := map_mul (galoisUnits σ)
  smul_one σ := map_one (galoisUnits σ)

end NumberField
