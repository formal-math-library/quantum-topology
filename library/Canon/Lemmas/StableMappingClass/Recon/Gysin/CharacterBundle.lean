/-
The line bundle of a character of a group acting on a space, and its Gysin sequence.
-/
import Canon.Lemmas.OpenCochains.Naturality
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The line bundle of a character

A subgroup `K` of a group acting on a space `Q` and a character `χ` of `K` give the quotient of
`Q × ℂ` by `K` over the orbit space of `K`.  It is a line bundle as soon as countably many
invariant open sets cover `Q`, each with a nowhere zero function of weight `χ`, and its part off
the zero section is the orbit space of the kernel of `χ` when `χ` has a continuous section.  So
the pull-back between the two orbit spaces has a Gysin sequence.

## Main definitions

* `StableMappingClass.Recon.CharacterFrame`: the invariant cover with the functions.
* `StableMappingClass.Recon.CharacterFrame.lineAtlas`: the atlas of the bundle.
* `StableMappingClass.Recon.CharacterFrame.euler`: its Euler class.

## Main results

* `StableMappingClass.Recon.CharacterFrame.gysin`: the Gysin sequence.
* `StableMappingClass.Recon.CharacterFrame.map_euler`: naturality.
-/

open Set Topology AlgebraicTopology OpenCochains

noncomputable section

namespace StableMappingClass.Recon

/-- The space of orbits of a subgroup. -/
abbrev OrbitSpace {G : Type*} [Group G] (K : Subgroup G) (Q : Type*) [MulAction G Q] :=
  MulAction.orbitRel.Quotient K Q

variable {G : Type} [Group G] {Q : Type} [TopologicalSpace Q] [MulAction G Q]

/-- The projection to the orbit space. -/
def toOrbitSpace (K : Subgroup G) : C(Q, OrbitSpace K Q) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- Two points have the same orbit when an element moves one to the other. -/
theorem toOrbitSpace_eq_iff {K : Subgroup G} {x y : Q} :
    toOrbitSpace K x = toOrbitSpace K y ↔ ∃ k : K, k • y = x :=
  Quotient.eq''

/-- The projection between the orbit spaces of two subgroups. -/
def orbitSpaceMap {H K : Subgroup G} (h : H ≤ K) : C(OrbitSpace H Q, OrbitSpace K Q) :=
  ⟨Quotient.lift (toOrbitSpace K) fun _ _ hab => by
    obtain ⟨k, rfl⟩ := hab
    exact toOrbitSpace_eq_iff.2 ⟨⟨k.1, h k.2⟩, rfl⟩,
    (toOrbitSpace K).continuous.quotient_lift _⟩

variable (K : Subgroup G) (χ : K →* ℂˣ)

/-- The orbits of `K` in `Q × ℂ` for the action by `χ` on `ℂ`. -/
def characterSetoid (Q : Type) [MulAction G Q] : Setoid (Q × ℂ) where
  r a b := ∃ k : K, k • b.1 = a.1 ∧ (χ k : ℂ) * b.2 = a.2
  iseqv :=
    ⟨fun a => ⟨1, one_smul _ _, by simp⟩,
      fun ⟨k, h1, h2⟩ => ⟨k⁻¹, by rw [← h1, inv_smul_smul],
        by rw [← h2, map_inv, Units.inv_mul_cancel_left]⟩,
      fun ⟨k, h1, h2⟩ ⟨l, h3, h4⟩ => ⟨k * l, by rw [mul_smul, h3, h1],
        by rw [map_mul, Units.val_mul, mul_assoc, h4, h2]⟩⟩

/-- The total space of the line bundle of a character. -/
abbrev CharacterLine (Q : Type) [MulAction G Q] : Type :=
  Quotient (characterSetoid K χ Q)

variable {K χ}

/-- The class of a pair. -/
def characterLineMk : C(Q × ℂ, CharacterLine K χ Q) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- Two pairs have the same class when an element moves one to the other. -/
theorem characterLineMk_eq_iff {a b : Q × ℂ} :
    characterLineMk (K := K) (χ := χ) a = characterLineMk b ↔
      ∃ k : K, k • b.1 = a.1 ∧ (χ k : ℂ) * b.2 = a.2 :=
  ⟨Quotient.exact, Quotient.sound (s := characterSetoid K χ Q)⟩

/-- The projection of the bundle. -/
def characterLineProj : C(CharacterLine K χ Q, OrbitSpace K Q) :=
  ⟨Quotient.lift (fun a : Q × ℂ => toOrbitSpace K a.1) fun _ _ ⟨k, h, _⟩ =>
    toOrbitSpace_eq_iff.2 ⟨k, h⟩, ((toOrbitSpace K).continuous.comp continuous_fst).quotient_lift _⟩

variable (K χ Q) in
/-- The bundle off its zero section. -/
def offZero : Set (CharacterLine K χ Q) :=
  characterLineMk '' {a | a.2 ≠ 0}

/-- A class is off the zero section exactly when its coordinate is not zero. -/
theorem mem_offZero_iff {a : Q × ℂ} :
    characterLineMk a ∈ offZero Q K χ ↔ a.2 ≠ 0 := by
  refine ⟨fun ⟨b, hb, h⟩ ha => hb ?_, fun ha => mem_image_of_mem _ ha⟩
  obtain ⟨k, -, h2⟩ := characterLineMk_eq_iff.1 h
  rw [← h2, ha, mul_zero]

variable (K χ Q) in
/-- Countably many invariant open sets covering `Q` with nowhere zero functions of weight `χ`. -/
structure CharacterFrame where
  /-- The open sets. -/
  domain : ℕ → Set Q
  isOpen : ∀ i, IsOpen (domain i)
  cover : ⋃ i, domain i = univ
  smul_mem : ∀ i (k : K), ∀ x ∈ domain i, k • x ∈ domain i
  /-- The functions. -/
  toFun : ℕ → Q → ℂ
  continuousOn : ∀ i, ContinuousOn (toFun i) (domain i)
  ne_zero : ∀ i, ∀ x ∈ domain i, toFun i x ≠ 0
  smul_eq : ∀ i (k : K), ∀ x ∈ domain i, toFun i (k • x) = (χ k : ℂ) * toFun i x

variable [ContinuousConstSMul G Q]

/-- The projection to the orbit space is an open quotient map. -/
theorem isOpenQuotientMap_toOrbitSpace (K : Subgroup G) :
    IsOpenQuotientMap (toOrbitSpace K : Q → OrbitSpace K Q) :=
  have : ContinuousConstSMul K Q := ⟨fun k => continuous_const_smul (k : G)⟩
  ⟨Quotient.mk_surjective, (toOrbitSpace K).continuous, isOpenMap_quotient_mk'_mul⟩

/-- The classes of pairs form an open quotient. -/
theorem isOpenQuotientMap_characterLineMk :
    IsOpenQuotientMap (characterLineMk : Q × ℂ → CharacterLine K χ Q) := by
  refine ⟨Quotient.mk_surjective, characterLineMk.continuous, fun O hO => ?_⟩
  refine (@isQuotientMap_quotient_mk' _ _ (characterSetoid K χ Q)).isOpen_preimage.1 ?_
  have h : (@Quotient.mk' _ (characterSetoid K χ Q)) ⁻¹' (characterLineMk '' O) =
      ⋃ k : K, (fun a : Q × ℂ => (k • a.1, (χ k : ℂ) * a.2)) ⁻¹' O := by
    ext a
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨k, h1, h2⟩ := characterLineMk_eq_iff.1 h
      exact ⟨k, by rwa [h1, h2]⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, characterLineMk_eq_iff.2 ⟨k, rfl, rfl⟩⟩
  rw [h]
  exact isOpen_iUnion fun k =>
    hO.preimage (((continuous_const_smul (k : G)).comp continuous_fst).prodMk
      (continuous_const.mul continuous_snd))

namespace CharacterFrame

variable (F : CharacterFrame Q K χ)

/-- The domains in the orbit space. -/
def base (i : ℕ) : Set (OrbitSpace K Q) :=
  toOrbitSpace K '' F.domain i

omit [ContinuousConstSMul G Q] in
/-- A domain is the preimage of its image. -/
theorem mem_base_iff {i : ℕ} {x : Q} : toOrbitSpace K x ∈ F.base i ↔ x ∈ F.domain i := by
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => mem_image_of_mem _ h⟩
  obtain ⟨k, rfl⟩ := toOrbitSpace_eq_iff.1 h.symm
  exact F.smul_mem i k y hy

/-- A domain over the orbit space is an open quotient. -/
theorem isOpenQuotientMap_base (i : ℕ) :
    IsOpenQuotientMap ((F.base i).restrictPreimage (toOrbitSpace K)) :=
  ⟨(isOpenQuotientMap_toOrbitSpace K).surjective.restrictPreimage _,
    (toOrbitSpace K).continuous.restrictPreimage,
    IsOpenMap.restrictPreimage (isOpenQuotientMap_toOrbitSpace K).isOpenMap _⟩

/-- The part of the bundle over a domain is an open quotient. -/
theorem isOpenQuotientMap_part (i : ℕ) :
    IsOpenQuotientMap ((characterLineProj ⁻¹' F.base i : Set (CharacterLine K χ Q)).restrictPreimage
      characterLineMk) :=
  ⟨isOpenQuotientMap_characterLineMk.surjective.restrictPreimage _,
    characterLineMk.continuous.restrictPreimage,
    IsOpenMap.restrictPreimage isOpenQuotientMap_characterLineMk.isOpenMap _⟩

/-- The chart over a domain as a map. -/
def chartFun (i : ℕ) (p : ↥(F.base i) × ℂ) :
    ↥(characterLineProj ⁻¹' F.base i : Set (CharacterLine K χ Q)) :=
  ⟨characterLineMk (p.1.1.out, p.2 * F.toFun i p.1.1.out), by
    change toOrbitSpace K p.1.1.out ∈ F.base i
    rw [show toOrbitSpace K p.1.1.out = p.1.1 from Quotient.out_eq _]
    exact p.1.2⟩

omit [ContinuousConstSMul G Q] in
/-- The chart on a point. -/
theorem chartFun_toOrbitSpace {i : ℕ} {x : Q} (hx : toOrbitSpace K x ∈ F.base i) (z : ℂ) :
    (F.chartFun i (⟨toOrbitSpace K x, hx⟩, z)).1 = characterLineMk (x, z * F.toFun i x) := by
  obtain ⟨k, hk⟩ := toOrbitSpace_eq_iff.1 (Quotient.out_eq (toOrbitSpace K x))
  refine characterLineMk_eq_iff.2 ⟨k, hk, ?_⟩
  change (χ k : ℂ) * (z * F.toFun i x) = z * F.toFun i (toOrbitSpace K x).out
  rw [← hk, F.smul_eq i k x (F.mem_base_iff.1 hx), mul_left_comm]

/-- The inverse of the chart. -/
def chartInv (i : ℕ) (w : ↥(characterLineProj ⁻¹' F.base i : Set (CharacterLine K χ Q))) :
    ↥(F.base i) × ℂ :=
  (⟨characterLineProj w.1, w.2⟩, w.1.out.2 / F.toFun i w.1.out.1)

omit [ContinuousConstSMul G Q] in
/-- The inverse of the chart on a pair. -/
theorem chartInv_characterLineMk {i : ℕ} {x : Q} {z : ℂ}
    (hx : characterLineMk (x, z) ∈ (characterLineProj ⁻¹' F.base i : Set (CharacterLine K χ Q))) :
    F.chartInv i ⟨characterLineMk (x, z), hx⟩ = (⟨toOrbitSpace K x, hx⟩, z / F.toFun i x) := by
  obtain ⟨k, hk1, hk2⟩ := characterLineMk_eq_iff.1
    (Quotient.out_eq (characterLineMk (K := K) (χ := χ) (x, z)))
  refine Prod.ext rfl ?_
  change (characterLineMk (K := K) (χ := χ) (x, z)).out.2 /
    F.toFun i (characterLineMk (K := K) (χ := χ) (x, z)).out.1 = _
  rw [← hk1, ← hk2, F.smul_eq i k x (F.mem_base_iff.1 hx)]
  exact mul_div_mul_left _ _ (χ k).ne_zero

/-- The chart over a domain. -/
def chart (i : ℕ) :
    ↥(F.base i) × ℂ ≃ₜ ↥(characterLineProj ⁻¹' F.base i : Set (CharacterLine K χ Q)) where
  toFun := F.chartFun i
  invFun := F.chartInv i
  left_inv p := by
    obtain ⟨⟨u, hu⟩, z⟩ := p
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    change F.chartInv i (F.chartFun i (⟨toOrbitSpace K x, hu⟩, z)) = (⟨toOrbitSpace K x, hu⟩, z)
    have e : F.chartFun i (⟨toOrbitSpace K x, hu⟩, z) =
        ⟨characterLineMk (x, z * F.toFun i x), hu⟩ :=
      Subtype.ext (F.chartFun_toOrbitSpace hu z)
    refine ((congrArg (F.chartInv i) e).trans (F.chartInv_characterLineMk hu)).trans ?_
    rw [mul_div_cancel_right₀ _ (F.ne_zero i x (F.mem_base_iff.1 hu))]
  right_inv w := by
    obtain ⟨w, hw⟩ := w
    obtain ⟨⟨x, z⟩, rfl⟩ := Quotient.mk_surjective w
    change F.chartFun i (F.chartInv i ⟨characterLineMk (x, z), hw⟩) = ⟨characterLineMk (x, z), hw⟩
    refine (congrArg (F.chartFun i) (F.chartInv_characterLineMk hw)).trans ?_
    refine Subtype.ext ((F.chartFun_toOrbitSpace _ _).trans ?_)
    rw [div_mul_cancel₀ _ (F.ne_zero i x (F.mem_base_iff.1 hw))]
  continuous_toFun := by
    refine ((F.isOpenQuotientMap_base i).prodMap
      IsOpenQuotientMap.id).isQuotientMap.continuous_iff.2 (continuous_induced_rng.2 ?_)
    have e : (Subtype.val ∘ F.chartFun i ∘
        Prod.map ((F.base i).restrictPreimage (toOrbitSpace K)) id) =
        fun p => characterLineMk (K := K) (χ := χ) (p.1.1, p.2 * F.toFun i p.1.1) :=
      funext fun p => F.chartFun_toOrbitSpace p.1.2 p.2
    rw [e]
    exact characterLineMk.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_snd.mul (((F.continuousOn i).comp_continuous continuous_subtype_val
        fun x => F.mem_base_iff.1 x.2).comp continuous_fst)))
  continuous_invFun := by
    refine (F.isOpenQuotientMap_part i).isQuotientMap.continuous_iff.2 ?_
    have e : (F.chartInv i ∘ (characterLineProj ⁻¹' F.base i : Set
        (CharacterLine K χ Q)).restrictPreimage characterLineMk) =
        fun p => (⟨toOrbitSpace K p.1.1, p.2⟩, p.1.2 / F.toFun i p.1.1) :=
      funext fun p => F.chartInv_characterLineMk p.2
    rw [e]
    refine (((toOrbitSpace K).continuous.comp (continuous_fst.comp
      continuous_subtype_val)).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).div ?_
        fun p => F.ne_zero i _ (F.mem_base_iff.1 p.2))
    exact (F.continuousOn i).comp_continuous (continuous_fst.comp continuous_subtype_val)
      fun p => F.mem_base_iff.1 p.2

/-- The atlas of the line bundle of the character. -/
def lineAtlas : LineAtlas (characterLineProj (K := K) (χ := χ) (Q := Q)) (offZero Q K χ) where
  U := F.base
  isOpen i := (isOpenQuotientMap_toOrbitSpace K).isOpenMap _ (F.isOpen i)
  cover := by
    refine eq_univ_of_forall fun u => ?_
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    obtain ⟨i, hi⟩ := mem_iUnion.1 (F.cover.symm ▸ mem_univ x : x ∈ ⋃ i, F.domain i)
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ hi⟩
  chart := F.chart
  proj_chart i p := Quotient.out_eq p.1.1
  mem_iff i p := by
    refine mem_offZero_iff.trans ?_
    have h : F.toFun i p.1.1.out ≠ 0 :=
      F.ne_zero i _ (F.mem_base_iff.1 (by
        rw [show toOrbitSpace K p.1.1.out = p.1.1 from Quotient.out_eq _]
        exact p.1.2))
    exact mul_ne_zero_iff.trans (and_iff_left h)
  change i j u hi hj := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    have hxi : F.toFun i x ≠ 0 := F.ne_zero i x (F.mem_base_iff.1 hi)
    have hxj : F.toFun j x ≠ 0 := F.ne_zero j x (F.mem_base_iff.1 hj)
    refine ⟨F.toFun j x / F.toFun i x, div_ne_zero hxj hxi, fun z => ?_⟩
    refine (F.chartFun_toOrbitSpace hj z).trans ((F.chartFun_toOrbitSpace hi _).trans ?_).symm
    rw [mul_right_comm, div_mul_cancel₀ _ hxi, mul_comm]

/-- The Euler class of the bundle of the character. -/
def euler (R : Type) [CommRing R] : singularCohomologyB R (OrbitSpace K Q) R 2 :=
  F.lineAtlas.euler R

section Gysin

variable [TopologicalSpace G] [ContinuousSMul G Q] {H : Subgroup G}
  (hH : ∀ a, a ∈ H ↔ ∃ ha : a ∈ K, χ ⟨a, ha⟩ = 1) (s : C(ℂˣ, G)) (hs : ∀ z, s z ∈ K)
  (hsχ : ∀ z, χ ⟨s z, hs z⟩ = z)

include hH in
omit [ContinuousConstSMul G Q] [TopologicalSpace Q] [TopologicalSpace G] [ContinuousSMul G Q] in
/-- The kernel lies in the group of the character. -/
theorem kernel_le : H ≤ K := fun a ha => ((hH a).1 ha).1

/-- The orbit space of the kernel goes to the bundle off the zero section. -/
def toOffZero : C(OrbitSpace H Q, ↥(offZero Q K χ)) :=
  ⟨Quotient.lift (fun x => ⟨characterLineMk (x, 1), mem_offZero_iff.2 one_ne_zero⟩)
    fun x y hxy => Subtype.ext <| by
      obtain ⟨h, rfl⟩ := hxy
      obtain ⟨ha, h1⟩ := (hH h.1).1 h.2
      exact characterLineMk_eq_iff.2 ⟨⟨h.1, ha⟩, rfl, by simp [h1]⟩,
    ((characterLineMk.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk
      _).quotient_lift _⟩

include hH hsχ in
omit [ContinuousConstSMul G Q] [ContinuousSMul G Q] [TopologicalSpace Q] in
/-- Dividing by the coordinate is unique up to the kernel. -/
theorem mul_mul_inv_mem (k : K) (z : ℂˣ) : s (χ k * z)⁻¹ * k.1 * (s z⁻¹)⁻¹ ∈ H := by
  refine (hH _).2 ⟨K.mul_mem (K.mul_mem (hs _) k.2) (K.inv_mem (hs _)), ?_⟩
  change χ (⟨s (χ k * z)⁻¹, hs _⟩ * k * ⟨s z⁻¹, hs _⟩⁻¹) = 1
  rw [map_mul χ, map_mul χ, map_inv χ, hsχ, hsχ, inv_inv, mul_assoc, inv_mul_cancel]

include hH hsχ in
omit [ContinuousConstSMul G Q] [ContinuousSMul G Q] [TopologicalSpace Q] in
/-- The orbit of the kernel of a point divided by its coordinate depends only on the class. -/
theorem toOrbitSpace_div_eq {a b : Q × ℂ} (hab : (characterSetoid K χ Q).r a b) (ha : a.2 ≠ 0)
    (hb : b.2 ≠ 0) :
    (Quotient.mk _ (s (Units.mk0 a.2 ha)⁻¹ • a.1) : OrbitSpace H Q) =
      Quotient.mk _ (s (Units.mk0 b.2 hb)⁻¹ • b.1) := by
  obtain ⟨k, h1, h2⟩ := hab
  have hu : Units.mk0 a.2 ha = χ k * Units.mk0 b.2 hb := Units.ext h2.symm
  refine Quotient.sound ⟨⟨_, mul_mul_inv_mem hH s hs hsχ k (Units.mk0 b.2 hb)⟩, ?_⟩
  change (s (χ k * Units.mk0 b.2 hb)⁻¹ * (k : G) * (s (Units.mk0 b.2 hb)⁻¹)⁻¹) •
    s (Units.mk0 b.2 hb)⁻¹ • b.1 = s (Units.mk0 a.2 ha)⁻¹ • a.1
  rw [hu, ← h1, Subgroup.smul_def, mul_smul, inv_smul_smul, mul_smul]

omit [TopologicalSpace G] [ContinuousSMul G Q] in
/-- The pairs off the zero section form an open quotient. -/
theorem isOpenQuotientMap_offZero :
    IsOpenQuotientMap ((offZero Q K χ).restrictPreimage characterLineMk) :=
  ⟨isOpenQuotientMap_characterLineMk.surjective.restrictPreimage _,
    characterLineMk.continuous.restrictPreimage,
    IsOpenMap.restrictPreimage isOpenQuotientMap_characterLineMk.isOpenMap _⟩

/-- The bundle off its zero section goes back to the orbit space of the kernel. -/
def ofOffZero (w : ↥(offZero Q K χ)) : OrbitSpace H Q :=
  toOrbitSpace H (s (Units.mk0 w.1.out.2 (mem_offZero_iff.1 (by
    rw [show characterLineMk w.1.out = w.1 from Quotient.out_eq w.1]
    exact w.2)))⁻¹ • w.1.out.1)

include hH hsχ in
omit [ContinuousConstSMul G Q] [ContinuousSMul G Q] in
/-- The way back on a pair. -/
theorem ofOffZero_characterLineMk {x : Q} {z : ℂ} (hz : z ≠ 0) :
    ofOffZero (H := H) s ⟨characterLineMk (K := K) (χ := χ) (x, z), mem_offZero_iff.2 hz⟩ =
      toOrbitSpace H (s (Units.mk0 z hz)⁻¹ • x) :=
  toOrbitSpace_div_eq hH s hs hsχ (Quotient.exact (Quotient.out_eq _)) _ _

include hH hsχ in
/-- **The bundle off its zero section is the orbit space of the kernel.** -/
def offZeroHomeomorph : OrbitSpace H Q ≃ₜ ↥(offZero Q K χ) where
  toFun := toOffZero hH
  invFun := ofOffZero s
  left_inv u := by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    refine (ofOffZero_characterLineMk hH s hs hsχ one_ne_zero).trans
      (toOrbitSpace_eq_iff.2 ⟨⟨s (Units.mk0 1 one_ne_zero)⁻¹, (hH _).2 ⟨hs _, ?_⟩⟩, rfl⟩)
    rw [hsχ, Units.mk0_one, inv_one]
  right_inv w := by
    obtain ⟨w, hw⟩ := w
    obtain ⟨⟨x, z⟩, rfl⟩ := Quotient.mk_surjective w
    have hz : z ≠ 0 := mem_offZero_iff.1 hw
    refine (congrArg (toOffZero hH) (ofOffZero_characterLineMk hH s hs hsχ hz)).trans
      (Subtype.ext (characterLineMk_eq_iff.2 ⟨⟨s (Units.mk0 z hz)⁻¹, hs _⟩, rfl, ?_⟩))
    rw [hsχ, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_mul_cancel₀ hz
  continuous_toFun := (toOffZero hH).continuous
  continuous_invFun := by
    refine isOpenQuotientMap_offZero.isQuotientMap.continuous_iff.2 ?_
    have e : (ofOffZero (H := H) s ∘ (offZero Q K χ).restrictPreimage characterLineMk) =
        fun p => toOrbitSpace H (s (Units.mk0 p.1.2 (mem_offZero_iff.1 p.2))⁻¹ • p.1.1) :=
      funext fun p => ofOffZero_characterLineMk hH s hs hsχ (mem_offZero_iff.1 p.2)
    rw [e]
    refine (toOrbitSpace H).continuous.comp (Continuous.smul (s.continuous.comp ?_)
      (continuous_fst.comp continuous_subtype_val))
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · simp only [Function.comp_def, Units.val_inv_eq_inv_val, Units.val_mk0]
      exact (continuous_snd.comp continuous_subtype_val).inv₀ fun p => mem_offZero_iff.1 p.2
    · simp only [inv_inv, Units.val_mk0]
      exact continuous_snd.comp continuous_subtype_val

include hsχ in
/-- **The Gysin sequence** of the projection between the orbit spaces of the kernel and of the
group of a character. -/
theorem gysin (R : Type) [CommRing R] :
    (∀ n, n < 2 → Function.Injective
      (singularCohomologyB.map R R n (orbitSpaceMap (Q := Q) (kernel_le hH)))) ∧
    (∀ n (b : singularCohomologyB R (OrbitSpace K Q) R (n + 2)),
      singularCohomologyB.map R R (n + 2) (orbitSpaceMap (Q := Q) (kernel_le hH)) b = 0 ↔
        ∃ a, cupProductB (LinearMap.mul R R) a (F.euler R) = b) ∧
    ∀ n, Function.Surjective
        (singularCohomologyB.map R R (n + 1) (orbitSpaceMap (Q := Q) (kernel_le hH))) →
      Function.Injective fun a : singularCohomologyB R (OrbitSpace K Q) R n =>
        cupProductB (LinearMap.mul R R) a (F.euler R) := by
  obtain ⟨η, hη, he⟩ := F.lineAtlas.exists_gysinData R
  have h := hasThomIso_of_thomHom hη
  have hz := F.lineAtlas.comp_zeroSection
  have hzq := F.lineAtlas.zeroSection_comp_homotopic
  let e := offZeroHomeomorph (Q := Q) hH s hs hsχ
  let E : C(OrbitSpace H Q, ↥(offZero Q K χ)) := e
  let p : C(↥(offZero Q K χ), OrbitSpace K Q) :=
    characterLineProj.comp ((ContinuousMap.id _).restrict (offZero Q K χ))
  have hf : orbitSpaceMap (Q := Q) (kernel_le hH) = p.comp E := by
    ext u
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    rfl
  have hbij : ∀ n, Function.Bijective (singularCohomologyB.map R R n E) := fun n =>
    singularCohomologyB.bijective_map_of_homotopyEquiv e.toHomotopyEquiv E rfl n
  have hmap : ∀ n b, singularCohomologyB.map R R n (orbitSpaceMap (Q := Q) (kernel_le hH)) b =
      singularCohomologyB.map R R n E (pullToComplement R characterLineProj (offZero Q K χ) n b) :=
    fun n b => by rw [hf, ← singularCohomologyB.map_map]; rfl
  refine ⟨fun n hn a b hab => h.injective_pullToComplement (η := η) hz (Nat.le_of_lt_succ hn)
    ((hbij n).1 (by rwa [← hmap, ← hmap])), fun n b => ?_, fun n hn => ?_⟩
  · rw [hmap, map_eq_zero_iff _ (hbij _).1, h.pullToComplement_eq_zero_iff hz hzq, he]
    rfl
  · have hsurj : Function.Surjective (pullToComplement R characterLineProj (offZero Q K χ)
        (n + 1)) := fun y => by
      obtain ⟨b, hb⟩ := hn (singularCohomologyB.map R R _ E y)
      exact ⟨b, (hbij _).1 (by rw [← hmap, hb])⟩
    have hi := h.injective_cup_eulerClass (z := F.lineAtlas.zeroSection) hzq hsurj
    rw [he] at hi
    exact hi

end Gysin

section Naturality

variable {G' : Type} [Group G'] {Q' : Type} [TopologicalSpace Q'] [MulAction G' Q']
  {K' : Subgroup G'} {χ' : K' →* ℂˣ} [ContinuousConstSMul G' Q'] (F' : CharacterFrame Q' K' χ')

/-- The map of orbit spaces of an equivariant map. -/
def orbitSpaceLift (φ : K' →* K) (g : C(Q', Q)) (hg : ∀ (k : K') x, g (k • x) = φ k • g x) :
    C(OrbitSpace K' Q', OrbitSpace K Q) :=
  ⟨Quotient.lift (fun x => toOrbitSpace K (g x)) fun a b hab => by
    obtain ⟨k, rfl⟩ := hab
    exact toOrbitSpace_eq_iff.2 ⟨φ k, (hg k b).symm⟩,
    ((toOrbitSpace K).continuous.comp g.continuous).quotient_lift _⟩

/-- **Naturality of the Euler class**: an equivariant map along a homomorphism that respects the
characters pulls the Euler class back to the Euler class. -/
theorem map_euler (R : Type) [CommRing R] (φ : K' →* K) (hφ : ∀ k, χ (φ k) = χ' k)
    (g : C(Q', Q)) (hg : ∀ (k : K') x, g (k • x) = φ k • g x) :
    singularCohomologyB.map R R 2 (orbitSpaceLift φ g hg) (F.euler R) = F'.euler R := by
  let Φ : C(CharacterLine K' χ' Q', CharacterLine K χ Q) :=
    ⟨Quotient.lift (fun a : Q' × ℂ => characterLineMk (g a.1, a.2)) fun a b ⟨k, h1, h2⟩ =>
      characterLineMk_eq_iff.2 ⟨φ k, by rw [← h1, hg], by rw [hφ, h2]⟩,
      (characterLineMk.continuous.comp ((g.continuous.comp continuous_fst).prodMk
        continuous_snd)).quotient_lift _⟩
  refine LineAtlas.map_euler (A := F.lineAtlas) (A' := F'.lineAtlas) (F := Φ) ?_ ?_ ?_
  · rintro i ⟨u, hu⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    obtain ⟨j, hj⟩ := mem_iUnion.1 (F.cover.symm ▸ mem_univ (g x) : g x ∈ ⋃ j, F.domain j)
    have hx : F'.toFun i x ≠ 0 := F'.ne_zero i x (F'.mem_base_iff.1 hu)
    have hgx : F.toFun j (g x) ≠ 0 := F.ne_zero j _ hj
    refine ⟨j, ⟨toOrbitSpace K (g x), F.mem_base_iff.2 hj⟩, F'.toFun i x / F.toFun j (g x),
      div_ne_zero hx hgx, ContinuousMap.ext fun z => ?_⟩
    refine (congrArg Φ (F'.chartFun_toOrbitSpace hu z)).trans ?_
    refine Eq.trans ?_ (F.chartFun_toOrbitSpace (F.mem_base_iff.2 hj) _).symm
    change characterLineMk (g x, z * F'.toFun i x) =
      characterLineMk (g x, F'.toFun i x / F.toFun j (g x) * z * F.toFun j (g x))
    rw [mul_right_comm, div_mul_cancel₀ _ hgx, mul_comm]
  · rintro _ ⟨a, ha, rfl⟩
    exact mem_offZero_iff.2 ha
  · ext w
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective w
    rfl

end Naturality

end CharacterFrame

end StableMappingClass.Recon
