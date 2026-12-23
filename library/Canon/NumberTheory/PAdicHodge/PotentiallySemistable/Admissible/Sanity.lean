import Canon.NumberTheory.PAdicHodge.PotentiallySemistable.Admissible
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

open Polynomial TensorProduct CategoryTheory PAdicHodge

noncomputable section

namespace PotentiallySemistableAdmissibleSanity

section Helpers

variable (q : ℕ) [Fact q.Prime]

/-- `ℚ_q^×` acting on `ℚ_q` by multiplication (the tautological character). -/
abbrev tautRep : Representation ℚ_[q] ℚ_[q]ˣ ℚ_[q] := characterRep q (MonoidHom.id _)

theorem tautRep_apply (u : ℚ_[q]ˣ) (v : ℚ_[q]) : tautRep q u v = u * v := by
  change algebraMap ℚ_[q] (Module.End ℚ_[q] ℚ_[q]) (u : ℚ_[q]) v = u * v
  rw [Module.algebraMap_end_apply, smul_eq_mul]

/-- The trivial action of `G` on `B = ℚ_q`. -/
def trivAct (G : Type) : G → ℚ_[q] →ₐ[ℚ_[q]] ℚ_[q] := fun _ ↦ AlgHom.id ℚ_[q] ℚ_[q]

/-- The trivial action of `G` on a `ℚ_q`-algebra `L`, with field parameter `K₀ = ℚ_q`. -/
def trivActOn (L : Type*) [CommRing L] [Algebra ℚ_[q] L] (G : Type) : G → L →ₐ[ℚ_[q]] L :=
  fun _ ↦ AlgHom.id ℚ_[q] L

theorem exists_ne_one (U : Set ℚ_[q]ˣ) (hU : IsOpen U) (h1 : (1 : ℚ_[q]ˣ) ∈ U) :
    ∃ u ∈ U, u ≠ 1 := by
  by_contra! h
  have hU1 : U = {1} := Set.eq_singleton_iff_unique_mem.2 ⟨h1, h⟩
  have ho := (Units.isOpenEmbedding_val (R := ℚ_[q])).isOpenMap U hU
  rw [hU1, Set.image_singleton, Units.val_one] at ho
  exact not_isOpen_singleton (1 : ℚ_[q]) ho

theorem lid_map_taut (u : ℚ_[q]ˣ) (y : ℚ_[q] ⊗[ℚ_[q]] ℚ_[q]) :
    TensorProduct.lid ℚ_[q] ℚ_[q]
      (AlgebraTensorModule.map (AlgHom.id ℚ_[q] ℚ_[q]).toLinearMap (tautRep q u) y) =
      u * TensorProduct.lid ℚ_[q] ℚ_[q] y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul a b =>
    rw [AlgebraTensorModule.map_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
      AlgHom.toLinearMap_apply, AlgHom.id_apply, tautRep_apply, smul_eq_mul, smul_eq_mul]
    ring
  | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, mul_add]

/-- A vector of `ℚ_q ⊗ ℚ_q` fixed by `u ≠ 1` is zero. -/
theorem eq_zero_of_taut_fixed (u : ℚ_[q]ˣ) (hu : u ≠ 1) (x : ℚ_[q] ⊗[ℚ_[q]] ℚ_[q])
    (hx : AlgebraTensorModule.map (AlgHom.id ℚ_[q] ℚ_[q]).toLinearMap (tautRep q u) x = x) :
    x = 0 := by
  have h := congrArg (TensorProduct.lid ℚ_[q] ℚ_[q]) hx
  rw [lid_map_taut] at h
  have hu' : (u : ℚ_[q]) - 1 ≠ 0 := sub_ne_zero.2 (fun h' ↦ hu (Units.val_eq_one.1 h'))
  have h0 : ((u : ℚ_[q]) - 1) * TensorProduct.lid ℚ_[q] ℚ_[q] x = 0 := by rw [sub_mul, h]; ring
  have h1 := (mul_eq_zero.1 h0).resolve_left hu'
  exact (TensorProduct.lid ℚ_[q] ℚ_[q]).map_eq_zero_iff.1 h1

theorem one_tmul_one_ne_zero : (1 : ℚ_[q]) ⊗ₜ[ℚ_[q]] (1 : ℚ_[q]) ≠ 0 := fun h ↦ by
  have h2 := congrArg (TensorProduct.lid ℚ_[q] ℚ_[q]) h
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at h2
  exact one_ne_zero h2

theorem isContinuousRep_taut : IsContinuousRep q (FDRep.of (tautRep q)) := fun v ↦ by
  have h : moduleTopology ℚ_[q] ℚ_[q] = (inferInstance : TopologicalSpace ℚ_[q]) :=
    (eq_moduleTopology ℚ_[q] ℚ_[q]).symm
  change @Continuous ℚ_[q]ˣ ℚ_[q] _ (moduleTopology ℚ_[q] ℚ_[q]) (fun u ↦ tautRep q u v)
  rw [h]
  simp only [tautRep_apply]
  exact Units.continuous_val.mul continuous_const

/-- The zero representation of `G`. -/
abbrev zeroRep (G : Type) [Group G] : FDRep ℚ_[q] G :=
  FDRep.of (Representation.trivial ℚ_[q] G PUnit)

instance (G : Type) [Group G] : Subsingleton (zeroRep q G) := inferInstanceAs (Subsingleton PUnit)

theorem isContinuousRep_zeroRep (G : Type) [Group G] [TopologicalSpace G] :
    IsContinuousRep q (zeroRep q G) := fun _ ↦ by
  let _ : TopologicalSpace (zeroRep q G) := moduleTopology ℚ_[q] _
  exact continuous_const

theorem tmul_eq_zero_of_subsingleton {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] [Subsingleton N] (z : M ⊗[R] N) : z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | tmul m n => rw [Subsingleton.elim n 0, tmul_zero]
  | add y z hy hz => rw [hy, hz, add_zero]

theorem characterRep_apply {G : Type} [Group G] (η : G →* ℚ_[q]ˣ) (g : G) (v : ℚ_[q]) :
    characterRep q η g v = η g * v := by
  change algebraMap ℚ_[q] (Module.End ℚ_[q] ℚ_[q]) (η g : ℚ_[q]) v = η g * v
  rw [Module.algebraMap_end_apply, smul_eq_mul]

theorem characterRep_one_apply {G : Type} [Group G] (g : G) :
    characterRep q (1 : G →* ℚ_[q]ˣ) g = 1 := by
  change algebraMap ℚ_[q] (Module.End ℚ_[q] ℚ_[q]) ((1 : ℚ_[q]ˣ) : ℚ_[q]) = 1
  rw [Units.val_one, map_one]

/-- For the trivial action on `L`, every vector of `L ⊗ ℚ_q(1)` is fixed. -/
theorem map_trivActOn_one (L : Type*) [CommRing L] [Algebra ℚ_[q] L] {G : Type} [Group G]
    (g : G) (x : L ⊗[ℚ_[q]] ℚ_[q]) :
    AlgebraTensorModule.map (trivActOn q L G g).toLinearMap (characterRep q 1 g) x = x := by
  rw [characterRep_one_apply, show trivActOn q L G g = AlgHom.id ℚ_[q] L from rfl,
    AlgHom.toLinearMap_id, Module.End.one_eq_id, AlgebraTensorModule.map_id, LinearMap.id_apply]

/-- A vector of `ℚ_q ⊗ ℚ_q(η)` fixed by `g` with `η(g) ≠ 1` is zero. -/
theorem eq_zero_of_characterRep_fixed {G : Type} [Group G] (η : G →* ℚ_[q]ˣ) (g : G)
    (hg : η g ≠ 1) (x : ℚ_[q] ⊗[ℚ_[q]] ℚ_[q])
    (hx : AlgebraTensorModule.map (AlgHom.id ℚ_[q] ℚ_[q]).toLinearMap (characterRep q η g) x = x) :
    x = 0 := by
  have hl : ∀ y : ℚ_[q] ⊗[ℚ_[q]] ℚ_[q], TensorProduct.lid ℚ_[q] ℚ_[q]
      (AlgebraTensorModule.map (AlgHom.id ℚ_[q] ℚ_[q]).toLinearMap (characterRep q η g) y) =
        η g * TensorProduct.lid ℚ_[q] ℚ_[q] y := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | tmul a b =>
      rw [AlgebraTensorModule.map_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
        AlgHom.toLinearMap_apply, AlgHom.id_apply, characterRep_apply, smul_eq_mul, smul_eq_mul]
      ring
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, mul_add]
  have h := congrArg (TensorProduct.lid ℚ_[q] ℚ_[q]) hx
  rw [hl] at h
  have hg' : (η g : ℚ_[q]) - 1 ≠ 0 := sub_ne_zero.2 (fun h' ↦ hg (Units.val_eq_one.1 h'))
  have h0 : ((η g : ℚ_[q]) - 1) * TensorProduct.lid ℚ_[q] ℚ_[q] x = 0 := by rw [sub_mul, h]; ring
  exact (TensorProduct.lid ℚ_[q] ℚ_[q]).map_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left hg')

/-- If `B^H = B` and `(B ⊗ V)^H = B ⊗ V`, the comparison map over `B^H` is bijective. -/
theorem bijective_liftBaseChange_of_forall_mem {G : Type} [Group G] {K₀ B V : Type*} [Field K₀]
    [CommRing B] [Algebra K₀ B] [Algebra ℚ_[q] B] [Algebra ℚ_[q] K₀] [IsScalarTower ℚ_[q] K₀ B]
    [AddCommGroup V] [Module ℚ_[q] V] (act : G → B →ₐ[K₀] B) (H : Subgroup G)
    (ρ : Representation ℚ_[q] G V) (hA : ∀ b, b ∈ fixedSubalgebra act H)
    (hM : ∀ x, x ∈ relInvariants q act H ρ) :
    Function.Bijective ((relInvariants q act H ρ).subtype.liftBaseChange B) := by
  set M := relInvariants q act H ρ
  have key : ∀ z (h : (M.subtype.liftBaseChange B) z ∈ M),
      (1 : B) ⊗ₜ[fixedSubalgebra act H] (⟨_, h⟩ : M) = z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => intro h; rw [show (⟨_, h⟩ : M) = 0 from Subtype.ext (map_zero _), tmul_zero]
    | tmul b m =>
      intro h
      rw [show (⟨_, h⟩ : M) = (⟨b, hA b⟩ : fixedSubalgebra act H) • m from
        Subtype.ext (by
          show (M.subtype.liftBaseChange B) (b ⊗ₜ m) = _
          rw [LinearMap.liftBaseChange_tmul]; rfl), ← smul_tmul,
        Subalgebra.smul_def, smul_eq_mul, mul_one]
    | add y z hy hz =>
      intro h
      rw [show (⟨_, h⟩ : M) = ⟨_, hM _⟩ + ⟨_, hM _⟩ from Subtype.ext (map_add _ y z), tmul_add,
        hy, hz]
  refine ⟨fun z w hzw ↦ ?_, fun y ↦ ⟨1 ⊗ₜ ⟨y, hM y⟩, ?_⟩⟩
  · rw [← key z (hM _), ← key w (hM _)]
    simp only [hzw]
  · rw [LinearMap.liftBaseChange_tmul, one_smul]
    rfl

end Helpers

variable (p : ℕ) [Fact p.Prime]

/-- The zero representation is potentially `B`-admissible, for any `B`. -/
theorem isPotentiallyAdmissible_zeroRep {G : Type} [Group G] [TopologicalSpace G] {K₀ B : Type*}
    [Field K₀] [CommRing B] [Algebra K₀ B] [Algebra ℚ_[p] B] [Algebra ℚ_[p] K₀]
    [IsScalarTower ℚ_[p] K₀ B] (act : G → B →ₐ[K₀] B) :
    IsPotentiallyAdmissible p act (zeroRep p G) := by
  have : Subsingleton (B ⊗[ℚ_[p]] zeroRep p G) :=
    ⟨fun a b ↦ (tmul_eq_zero_of_subsingleton a).trans (tmul_eq_zero_of_subsingleton b).symm⟩
  have : Subsingleton (relInvariants p act (⊤ : OpenSubgroup G) (zeroRep p G).ρ) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  refine ⟨isContinuousRep_zeroRep p G, ⊤, fun z w _ ↦ ?_, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  rw [tmul_eq_zero_of_subsingleton z, tmul_eq_zero_of_subsingleton w]

/-- `ℚ_p^×` acting on `ℚ_p` by multiplication is not potentially `ℚ_p`-admissible (trivial action):
every open subgroup contains `u ≠ 1`, so `(ℚ_p ⊗ V)^H = 0`. -/
theorem not_isPotentiallyAdmissible_taut :
    ¬ IsPotentiallyAdmissible p (trivAct p ℚ_[p]ˣ) (FDRep.of (tautRep p)) := by
  rintro ⟨-, H, -, hsurj⟩
  obtain ⟨u, hu, hu1⟩ := exists_ne_one p H H.isOpen H.one_mem
  have hzero : ∀ z, ((relInvariants p (trivAct p ℚ_[p]ˣ) (H : Subgroup ℚ_[p]ˣ)
      (FDRep.of (tautRep p)).ρ).subtype.liftBaseChange ℚ_[p]) z = 0 := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul b x =>
      rw [show x = 0 from Subtype.ext (eq_zero_of_taut_fixed p u hu1 x.1 (x.2 u hu)), tmul_zero,
        map_zero]
    | add y z hy hz => rw [map_add, hy, hz, add_zero]
  obtain ⟨z, hz⟩ := hsurj (1 ⊗ₜ 1)
  exact one_tmul_one_ne_zero p (hz.symm.trans (hzero z))

/-- Over a discrete `G` (so `1` is an open subgroup), every `ℚ_p(η)` is potentially
`ℚ_p`-admissible for the trivial action on `B = ℚ_p`, through `H = 1`. For `η ≠ 1` it is not
`ℚ_p`-admissible (`not_isAdmissibleCharacter_of_ne_one`), so only a proper open subgroup works. -/
theorem isPotentiallyAdmissible_characterRep_of_discrete (G : Type) [Group G]
    [TopologicalSpace G] [DiscreteTopology G] (η : G →* ℚ_[p]ˣ) :
    IsPotentiallyAdmissible p (trivAct p G) (FDRep.of (characterRep p η)) := by
  refine ⟨fun v ↦ ?_, { toSubgroup := ⊥, isOpen' := isOpen_discrete _ },
    bijective_liftBaseChange_of_forall_mem p _ _ _ (fun _ _ _ ↦ rfl) fun x h hh ↦ ?_⟩
  · let _ : TopologicalSpace (FDRep.of (characterRep p η)) := moduleTopology ℚ_[p] _
    exact continuous_of_discreteTopology
  · rw [Subgroup.mem_bot.1 hh, map_one]
    exact LinearMap.congr_fun AlgebraTensorModule.map_id x

/-- A nontrivial character is not `ℚ_p`-admissible for the trivial action on `B = ℚ_p`: its
invariants `(ℚ_p ⊗ ℚ_p(η))^G` are `0`. -/
theorem not_isAdmissibleCharacter_of_ne_one (G : Type) [Group G] (η : G →* ℚ_[p]ˣ)
    (hη : η ≠ 1) : ¬ IsAdmissibleCharacter p (trivAct p G) η := by
  rintro ⟨-, hsurj⟩
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hη
  have hzero : ∀ z, ((relInvariants p (trivAct p G) ⊤ (characterRep p η)).subtype.liftBaseChange
      ℚ_[p]) z = 0 := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul b x =>
      rw [show x = 0 from Subtype.ext (eq_zero_of_characterRep_fixed p η g hg x.1
        (x.2 g (Subgroup.mem_top g))), tmul_zero, map_zero]
    | add y z hy hz => rw [map_add, hy, hz, add_zero]
  obtain ⟨z, hz⟩ := hsurj (1 ⊗ₜ 1)
  exact one_tmul_one_ne_zero p (hz.symm.trans (hzero z))

/-- With `I = G = ℚ_ℓ^×`, multiplication on `ℚ_ℓ` is not potentially unipotent. -/
theorem not_isPotentiallyUnipotent_taut (ℓ : ℕ) [Fact ℓ.Prime] :
    ¬ IsPotentiallyUnipotent ℓ (⊤ : Subgroup ℚ_[ℓ]ˣ) (FDRep.of (tautRep ℓ)) := by
  rintro ⟨-, U, hU⟩
  have hopen : IsOpen (Subtype.val '' (U : Set (⊤ : Subgroup ℚ_[ℓ]ˣ))) := by
    have ht : IsOpen ((⊤ : Subgroup ℚ_[ℓ]ˣ) : Set ℚ_[ℓ]ˣ) := by
      rw [Subgroup.coe_top]; exact isOpen_univ
    exact ht.isOpenEmbedding_subtypeVal.isOpenMap _ U.isOpen
  obtain ⟨u, ⟨v, hv, rfl⟩, hu1⟩ := exists_ne_one ℓ _ hopen ⟨1, U.one_mem, rfl⟩
  obtain ⟨n, hn⟩ := hU v hv
  have h1 := LinearMap.congr_fun hn 1
  have hv' : (FDRep.of (tautRep ℓ)).ρ (v : ℚ_[ℓ]ˣ) - 1 =
      algebraMap ℚ_[ℓ] (Module.End ℚ_[ℓ] ℚ_[ℓ]) (((v : ℚ_[ℓ]ˣ) : ℚ_[ℓ]) - 1) := by
    rw [map_sub, map_one]; rfl
  rw [hv', ← map_pow, Module.algebraMap_end_apply, smul_eq_mul, mul_one,
    LinearMap.zero_apply] at h1
  have h2 := isNilpotent_iff_eq_zero.1 ⟨n, h1⟩
  exact hu1 (Units.val_eq_one.1 (sub_eq_zero.1 h2))

/-- With trivial inertia (`I = 1`), every continuous representation is potentially semi-stable
(here: multiplication on `ℚ_ℓ`). -/
theorem isPotentiallyUnipotent_taut_bot (ℓ : ℕ) [Fact ℓ.Prime] :
    IsPotentiallyUnipotent ℓ (⊥ : Subgroup ℚ_[ℓ]ˣ) (FDRep.of (tautRep ℓ)) := by
  refine ⟨isContinuousRep_taut ℓ, ⊤, fun g _ ↦ ?_⟩
  rw [Subgroup.mem_bot.1 g.2, map_one, sub_self]
  exact IsNilpotent.zero

/-- `ℤˣ = {±1}` with the discrete topology. -/
def DiscSign : Type := ℤˣ

instance : CommGroup DiscSign := inferInstanceAs (CommGroup ℤˣ)
instance : TopologicalSpace DiscSign := ⊥
instance : DiscreteTopology DiscSign := ⟨rfl⟩

/-- The sign character `{±1} → ℚ_ℓ^×`. -/
def sgn (ℓ : ℕ) [Fact ℓ.Prime] : DiscSign →* ℚ_[ℓ]ˣ :=
  Units.map (Int.castRingHom ℚ_[ℓ]).toMonoidHom

/-- With `I = G = {±1}` (discrete), the sign character is potentially semi-stable through the
proper open subgroup `1` of `I`, although `I` itself does not act unipotently (`−1` acts by
`−1`). -/
theorem isPotentiallyUnipotent_sgn (ℓ : ℕ) [Fact ℓ.Prime] :
    IsPotentiallyUnipotent ℓ (⊤ : Subgroup DiscSign) (FDRep.of (characterRep ℓ (sgn ℓ))) := by
  refine ⟨fun v ↦ ?_, { toSubgroup := ⊥, isOpen' := isOpen_discrete _ }, fun g hg ↦ ?_⟩
  · let _ : TopologicalSpace (FDRep.of (characterRep ℓ (sgn ℓ))) := moduleTopology ℚ_[ℓ] _
    exact continuous_of_discreteTopology
  · rw [show g = 1 from Subgroup.mem_bot.1 hg, OneMemClass.coe_one, map_one, sub_self]
    exact IsNilpotent.zero

/-- With `I = 1`, `B = ℚ_p` trivial, `V = ℚ_p(u)`: the action of `G` on `(B ⊗ V)^I` is not
trivial. -/
theorem relInvariantsRep_taut_ne (u : ℚ_[p]ˣ) (hu : u ≠ 1) :
    ∃ x, relInvariantsRep p (trivAct p ℚ_[p]ˣ) rfl (fun _ _ ↦ rfl) ⊥ (tautRep p)
      (u : ℚ_[p]ˣ ⧸ (⊥ : Subgroup ℚ_[p]ˣ)) x ≠ x := by
  refine ⟨⟨1 ⊗ₜ 1, fun h hh ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [Subgroup.mem_bot.1 hh, map_one]; rfl
  · have h2 := congrArg (fun z : relInvariants p (trivAct p ℚ_[p]ˣ) ⊥ (tautRep p) ↦
      TensorProduct.lid ℚ_[p] ℚ_[p] z.1) h
    change TensorProduct.lid ℚ_[p] ℚ_[p] (AlgebraTensorModule.map
      (AlgHom.id ℚ_[p] ℚ_[p]).toLinearMap (tautRep p u) (1 ⊗ₜ 1)) =
        TensorProduct.lid ℚ_[p] ℚ_[p] (1 ⊗ₜ 1) at h2
    rw [lid_map_taut, TensorProduct.lid_tmul, one_smul, mul_one] at h2
    exact hu (Units.val_eq_one.1 h2)

/-- `G`-invariant vectors of `(B ⊗ V)^I` are fixed by `G ⧸ I`. -/
theorem relInvariantsRep_apply_of_mem_invariants {G : Type} [Group G] {K₀ B V : Type*} [Field K₀]
    [CommRing B] [Algebra K₀ B] [Algebra ℚ_[p] B] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ B]
    [AddCommGroup V] [Module ℚ_[p] V] (act : G → B →ₐ[K₀] B) (hone : act 1 = AlgHom.id K₀ B)
    (hmul : ∀ g h, act (g * h) = (act g).comp (act h)) (I : Subgroup G) [I.Normal]
    (ρ : Representation ℚ_[p] G V) (x : relInvariants p act I ρ)
    (hx : x.1 ∈ PeriodData.invariants p act ρ) (g : G) :
    relInvariantsRep p act hone hmul I ρ (g : G ⧸ I) x = x :=
  Subtype.ext (LinearMap.mem_eqLocus.1 ((Submodule.mem_iInf _).1 hx g))

theorem mem_relInvariants_bot' {G : Type} [Group G] {K₀ B V : Type*} [Field K₀] [CommRing B]
    [Algebra K₀ B] [Algebra ℚ_[p] B] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ B] [AddCommGroup V]
    [Module ℚ_[p] V] (act : G → B →ₐ[K₀] B) (hact : act 1 = AlgHom.id K₀ B)
    (ρ : Representation ℚ_[p] G V) (x : B ⊗[ℚ_[p]] V) : x ∈ relInvariants p act ⊥ ρ := by
  intro h hh
  rw [Subgroup.mem_bot.1 hh, hact, map_one, AlgHom.toLinearMap_id, Module.End.one_eq_id,
    AlgebraTensorModule.map_id, LinearMap.id_apply]

section Period

variable {Kbar : Type*} [NormedField Kbar] {Bcris : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris]
  {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris] {G : Type} [Group G]
  [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR] [Algebra Bcris BdR] [Algebra Kbar BdR]
  [Algebra K BdR] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  (P : PeriodData p K₀ K Kbar G Bcris BdR)

theorem bstAction_one : P.bstAction p 1 = AlgHom.id K₀ (Bst Bcris) := by
  have hc : P.cocycle 1 = 0 := by
    have := P.cocycle_mul 1 1
    rw [one_mul, P.act_one, AlgHom.id_apply] at this
    exact left_eq_add.1 this
  refine Polynomial.algHom_ext' (AlgHom.ext fun b ↦ ?_) ?_
  · simp only [PeriodData.bstAction, P.act_one, AlgHom.coe_comp,
      AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, CAlgHom_apply,
      map_C, RingHom.coe_coe, AlgHom.coe_id, id_eq, aeval_C, algebraMap_eq]
  · simp only [PeriodData.bstAction, hc, map_zero, add_zero, AlgHom.coe_comp,
      AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, map_X, aeval_X,
      AlgHom.coe_id, id_eq]

variable [Algebra ℚ_[p] K₀]

section St

variable [IsScalarTower ℚ_[p] K₀ Bcris]

/-- `I = 1`: `D_{st,P}(V) = B_st ⊗ V`. -/
theorem mem_dstInertia_bot (ρ : Representation ℚ_[p] G V) (x : Bst Bcris ⊗[ℚ_[p]] V) :
    x ∈ dstInertia p P ⊥ ρ :=
  mem_relInvariants_bot' p _ (bstAction_one p P) ρ x

/-- `I = G`: `D_{st,P}(V) = D_st(V) = (B_st ⊗ V)^G`. -/
theorem coe_dstInertia_top (ρ : Representation ℚ_[p] G V) :
    (dstInertia p P ⊤ ρ : Set (Bst Bcris ⊗[ℚ_[p]] V)) =
      PeriodData.invariants p (P.bstAction p) ρ := by
  ext x
  simp only [SetLike.mem_coe, PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.id_coe, id_eq]
  exact ⟨fun h g ↦ h g (Subgroup.mem_top g), fun h g _ ↦ h g⟩

/-- Some `g` moves `u ⊗ 1 ∈ D_{st,P}(ℚ_p)` for `I = 1` (`g u = u + κ(g)`, `κ ≠ 0`). -/
theorem dstInertiaRep_ne :
    ∃ (g : G) (x : _),
      dstInertiaRep p P ⊥ (Representation.trivial ℚ_[p] G ℚ_[p]) (g : G ⧸ ⊥) x ≠ x := by
  obtain ⟨g, hg⟩ := P.cocycle_not_coboundary 0
  rw [map_zero, sub_zero] at hg
  refine ⟨g, ⟨X ⊗ₜ 1, mem_dstInertia_bot p P _ _⟩, fun h ↦ ?_⟩
  have h2 := congrArg (fun z : relInvariants p (P.bstAction p) ⊥
    (Representation.trivial ℚ_[p] G ℚ_[p]) ↦ TensorProduct.rid ℚ_[p] (Bst Bcris) z.1) h
  change TensorProduct.rid ℚ_[p] (Bst Bcris) (AlgebraTensorModule.map (P.bstAction p g).toLinearMap
    (Representation.trivial ℚ_[p] G ℚ_[p] g) (X ⊗ₜ 1)) =
      TensorProduct.rid ℚ_[p] (Bst Bcris) (X ⊗ₜ 1) at h2
  rw [AlgebraTensorModule.map_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul,
    Representation.trivial_apply, one_smul, AlgHom.toLinearMap_apply] at h2
  simp only [PeriodData.bstAction, AlgHom.coe_comp, AlgHom.coe_restrictScalars', coe_mapAlgHom,
    Function.comp_apply, map_X, aeval_X, add_eq_left, C_eq_zero] at h2
  exact hg h2

/-- `D_st(V) ⊆ D_{st,P}(V)^{G_k}`. -/
theorem dstInertiaRep_apply_of_mem_invariants (I : Subgroup G) [I.Normal]
    (ρ : Representation ℚ_[p] G V) (x : dstInertia p P I ρ)
    (hx : x.1 ∈ PeriodData.invariants p (P.bstAction p) ρ) (g : G) :
    dstInertiaRep p P I ρ (g : G ⧸ I) x = x :=
  Subtype.ext (LinearMap.mem_eqLocus.1 ((Submodule.mem_iInf _).1 hx g))

end St

variable [Algebra K₀ BdR] [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] BdR]
  [IsScalarTower ℚ_[p] K₀ BdR]

/-- `I = 1`: `D_{dR,P}(V) = B_dR ⊗ V`. -/
theorem mem_ddrInertia_bot (ρ : Representation ℚ_[p] G V) (x : BdR ⊗[ℚ_[p]] V) :
    x ∈ ddrInertia p P ⊥ ρ :=
  mem_relInvariants_bot' p _ (AlgHom.ext fun b ↦ RingHom.congr_fun P.actDR_one b) ρ x

/-- `I = G`: `D_{dR,P}(V) = D_dR(V) = (B_dR ⊗ V)^G`. -/
theorem coe_ddrInertia_top (ρ : Representation ℚ_[p] G V) :
    (ddrInertia p P ⊤ ρ : Set (BdR ⊗[ℚ_[p]] V)) = PeriodData.invariants p (P.actDRAlgHom p) ρ := by
  ext x
  simp only [SetLike.mem_coe, PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
    LinearMap.id_coe, id_eq]
  exact ⟨fun h g ↦ h g (Subgroup.mem_top g), fun h g _ ↦ h g⟩

/-- If `g` moves some `y ∈ K̄`, then `g ∈ G_k` acts nontrivially on `D_{dR,P}(ℚ_p)` for `I = 1`. -/
theorem ddrInertiaRep_ne (g : G) (y : Kbar) (hy : g • y ≠ y) :
    ∃ x, ddrInertiaRep p P ⊥ (Representation.trivial ℚ_[p] G ℚ_[p]) (g : G ⧸ ⊥) x ≠ x := by
  refine ⟨⟨algebraMap Kbar BdR y ⊗ₜ 1, mem_ddrInertia_bot p P _ _⟩, fun h ↦ ?_⟩
  have h2 := congrArg (fun z : relInvariants p (P.actDRAlgHom p) ⊥
    (Representation.trivial ℚ_[p] G ℚ_[p]) ↦ TensorProduct.rid ℚ_[p] BdR z.1) h
  change TensorProduct.rid ℚ_[p] BdR (AlgebraTensorModule.map (P.actDRAlgHom p g).toLinearMap
    (Representation.trivial ℚ_[p] G ℚ_[p] g) (algebraMap Kbar BdR y ⊗ₜ 1)) =
      TensorProduct.rid ℚ_[p] BdR (algebraMap Kbar BdR y ⊗ₜ 1) at h2
  rw [AlgebraTensorModule.map_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul,
    Representation.trivial_apply, one_smul, AlgHom.toLinearMap_apply] at h2
  change P.actDR g (algebraMap Kbar BdR y) = _ at h2
  rw [P.actDR_algebraMap_kbar] at h2
  exact hy ((algebraMap Kbar BdR).injective h2)

/-- `D_dR(V) ⊆ D_{dR,P}(V)^{G_k}`. -/
theorem ddrInertiaRep_apply_of_mem_invariants (I : Subgroup G) [I.Normal]
    (ρ : Representation ℚ_[p] G V) (x : ddrInertia p P I ρ)
    (hx : x.1 ∈ PeriodData.invariants p (P.actDRAlgHom p) ρ) (g : G) :
    ddrInertiaRep p P I ρ (g : G ⧸ I) x = x :=
  Subtype.ext (LinearMap.mem_eqLocus.1 ((Submodule.mem_iInf _).1 hx g))

end Period

/-- The character of `ℚ_p(η)` is `η` (not `η⁻¹`). -/
theorem repCharacter_characterRep {G : Type} [Group G] (η : G →* ℚ_[p]ˣ) :
    repCharacter p (FDRep.of (characterRep p η)) = η := by
  refine MonoidHom.ext fun g ↦ Units.ext ?_
  change LinearMap.det (algebraMap ℚ_[p] (Module.End ℚ_[p] ℚ_[p]) (η g : ℚ_[p])) = (η g : ℚ_[p])
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.det_smul, map_one, Module.finrank_self, pow_one,
    mul_one]

/-- For `dim V = 1`, `g v = η(g) v`. -/
theorem rho_apply_eq_repCharacter_smul {G : Type} [Group G] (W : FDRep ℚ_[p] G)
    (hW : Module.finrank ℚ_[p] W = 1) (g : G) (v : W) :
    W.ρ g v = (repCharacter p W g : ℚ_[p]) • v := by
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hW (W.ρ g)
  have hdet : (repCharacter p W g : ℚ_[p]) = c := by
    change LinearMap.det (W.ρ g) = c
    rw [hc, LinearMap.det_smul, LinearMap.det_id, hW, pow_one, mul_one]
  rw [hdet, hc]
  rfl

/-- The tautological character of `ℚ_p^×` is not `ℚ_p`-admissible (trivial action). -/
theorem not_isAdmissibleCharacter_taut :
    ¬ IsAdmissibleCharacter p (trivAct p ℚ_[p]ˣ) (MonoidHom.id _) := by
  rintro ⟨-, hsurj⟩
  have hu : Units.mk0 (2 : ℚ_[p]) two_ne_zero ≠ 1 := fun h ↦ by
    have := congrArg Units.val h
    norm_num at this
  have hzero : ∀ z, ((relInvariants p (trivAct p ℚ_[p]ˣ) ⊤ (tautRep p)).subtype.liftBaseChange
      ℚ_[p]) z = 0 := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul b x =>
      rw [show x = 0 from Subtype.ext (eq_zero_of_taut_fixed p _ hu x.1
        (x.2 _ (Subgroup.mem_top _))), tmul_zero, map_zero]
    | add y z hy hz => rw [map_add, hy, hz, add_zero]
  obtain ⟨z, hz⟩ := hsurj (1 ⊗ₜ 1)
  exact one_tmul_one_ne_zero p (hz.symm.trans (hzero z))

/-- The trivial character is `ℚ_p`-admissible (trivial action): `D(ℚ_p) = ℚ_p ⊗ ℚ_p`, `B^G = ℚ_p`
and the comparison map is bijective. -/
theorem isAdmissibleCharacter_one (G : Type) [Group G] :
    IsAdmissibleCharacter p (trivAct p G) 1 :=
  bijective_liftBaseChange_of_forall_mem p _ _ _ (fun _ _ _ ↦ rfl)
    fun x g _ ↦ map_trivActOn_one p ℚ_[p] g x

/-- For every field `L ⊇ ℚ_p` and the trivial action of `G` on `L` (field parameter `K₀ = ℚ_p`),
the trivial character is `L`-admissible: `L^G = L`, `(L ⊗ ℚ_p)^G = L ⊗ ℚ_p`, and
`L ⊗_{L^G} (L ⊗ ℚ_p) → L ⊗ ℚ_p` is bijective. A comparison over `K₀ = ℚ_p` instead would fail
as soon as `[L : ℚ_p] > 1` (`L ⊗_{ℚ_p} L` has `L`-rank `[L : ℚ_p]`). -/
theorem isAdmissibleCharacter_trivActOn_one (L : Type*) [Field L] [Algebra ℚ_[p] L] (G : Type)
    [Group G] : IsAdmissibleCharacter p (trivActOn p L G) 1 :=
  bijective_liftBaseChange_of_forall_mem p _ _ _ (fun _ _ _ ↦ rfl)
    fun x g _ ↦ map_trivActOn_one p L g x

section Unramified

variable (Kbar : Type) [Field Kbar] [Algebra ℚ_[p] Kbar]

/-- `ℚ_{p^0} = ℚ_p`. -/
theorem finrank_unramifiedExt_zero : Module.finrank ℚ_[p] (UnramifiedExt p Kbar 0) = 1 := by
  have hf : (X ^ p ^ 0 - X : ℚ_[p][X]) = 0 := by rw [pow_zero, pow_one, sub_self]
  change Module.finrank ℚ_[p]
    (IntermediateField.adjoin ℚ_[p] ((X ^ p ^ 0 - X : ℚ_[p][X]).rootSet Kbar)) = 1
  rw [hf, rootSet_zero, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]

variable [IsAlgClosed Kbar]

/-- `ℚ_{p^r} ⊆ K̄` is a splitting field of `X^{p^r} − X` over `ℚ_p`. -/
instance isSplittingField_unramifiedExt (r : ℕ) :
    IsSplittingField ℚ_[p] (UnramifiedExt p Kbar r) (X ^ p ^ r - X) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance normal_unramifiedExt (r : ℕ) : Normal ℚ_[p] (UnramifiedExt p Kbar r) :=
  Normal.of_isSplittingField (X ^ p ^ r - X)

instance finiteDimensional_unramifiedExt (r : ℕ) :
    FiniteDimensional ℚ_[p] (UnramifiedExt p Kbar r) :=
  IsSplittingField.finiteDimensional _ (X ^ p ^ r - X)

/-- `X^{p^r} − X` splits in `ℚ_{p^r}`. -/
theorem splits_unramifiedExt (r : ℕ) :
    Splits ((X ^ p ^ r - X : ℚ_[p][X]).map (algebraMap ℚ_[p] (UnramifiedExt p Kbar r))) :=
  (IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)).splits

/-- `Gal(K̄/ℚ_p)`, acting on `K̄`. -/
abbrev AbsGal : Type _ := Kbar ≃ₐ[ℚ_[p]] Kbar

/-- `ℚ_{p^r}` with its Galois action: `Gal(K̄/ℚ_p)` acting by restriction to `ℚ_{p^r}`. -/
def galRep (r : ℕ) : Representation ℚ_[p] (AbsGal p Kbar) (UnramifiedExt p Kbar r) where
  toFun g := (AlgEquiv.restrictNormalHom (UnramifiedExt p Kbar r) g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

/-- Semilinearity (F–O Def. 7.23, §7.2.8 Examples (1)): `ℚ_{p^r}` with its Galois action is a
`ℚ_{p^r}`-representation through multiplication, `g(λ v) = g(λ) g(v)`. The Galois action does not
fix `ℚ_{p^r}` (for `r ≥ 2`), so multiplication does not commute with it: a linear reading of the
structure fails here. -/
theorem hasUnramifiedStructure_galRep (r : ℕ) :
    HasUnramifiedStructure p Kbar r (FDRep.of (galRep p Kbar r)) :=
  ⟨Algebra.lmul ℚ_[p] (UnramifiedExt p Kbar r), fun g a b hab ↦ LinearMap.ext fun v ↦ by
    change AlgEquiv.restrictNormalHom _ g (a * v) = b * AlgEquiv.restrictNormalHom _ g v
    have hb : AlgEquiv.restrictNormalHom (UnramifiedExt p Kbar r) g a = b :=
      Subtype.ext ((AlgEquiv.restrictNormalHom_apply _ g a).trans hab.symm)
    rw [map_mul, hb]⟩

/-- `ℚ_{p^r}` with trivial `G`-action is a `ℚ_{p^r}`-representation (multiplication) when `G`
fixes `ℚ_{p^r} ⊆ K̄` (the linear special case of semilinearity). -/
theorem hasUnramifiedStructure_self (G : Type) [Group G] [MulSemiringAction G Kbar]
    [SMulCommClass G ℚ_[p] Kbar] (r : ℕ)
    (hG : ∀ (g : G) (a : UnramifiedExt p Kbar r), g • (a : Kbar) = a) :
    HasUnramifiedStructure p Kbar r
      (FDRep.of (Representation.trivial ℚ_[p] G (UnramifiedExt p Kbar r))) :=
  ⟨Algebra.lmul ℚ_[p] (UnramifiedExt p Kbar r), fun g a b hab ↦ by
    rw [Subtype.ext (hab.trans (hG g a))]
    exact (Commute.one_right _).symm.eq⟩

/-- The zero representation carries a `ℚ_{p^r}`-structure for every `r`. -/
theorem hasUnramifiedStructure_zeroRep (G : Type) [Group G] [MulSemiringAction G Kbar]
    [SMulCommClass G ℚ_[p] Kbar] (r : ℕ) : HasUnramifiedStructure p Kbar r (zeroRep p G) := by
  have : Subsingleton (Module.End ℚ_[p] (zeroRep p G)) :=
    ⟨fun f g ↦ LinearMap.ext fun x ↦ Subsingleton.elim _ _⟩
  refine ⟨
    { toFun := 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      commutes' := fun _ ↦ Subsingleton.elim _ _ }, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩

/-- A root of `X^{p^2} − X` in `ℚ_p` has norm at most `1`. -/
theorem norm_le_one_of_pow_eq_self (x : ℚ_[p]) (hx : x ^ (p ^ 2) = x) : ‖x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp only [norm_zero, zero_le_one]
  have hn : p ^ 2 - 1 ≠ 0 := by
    have := Nat.one_lt_pow two_ne_zero (Fact.out : p.Prime).one_lt; omega
  have h1 : x ^ (p ^ 2 - 1) = 1 := by
    have hx' : x ^ (p ^ 2 - 1) * x = 1 * x := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), hx,
        one_mul]
    exact mul_right_cancel₀ h0 hx'
  have h2 : ‖x‖ ^ (p ^ 2 - 1) = 1 := by rw [← norm_pow, h1, norm_one]
  exact ((pow_eq_one_iff_of_nonneg (norm_nonneg x) hn).1 h2).le

/-- Hensel uniqueness: two roots of `X^{p^2} − X` in `ℤ_p` congruent mod `p` are equal
(`‖f'(z)‖ = ‖p^2 z^{p^2-1} − 1‖ = 1`). -/
theorem eq_of_pow_eq_self_of_norm_sub_lt (z z' : ℤ_[p]) (hz : z ^ (p ^ 2) = z)
    (hz' : z' ^ (p ^ 2) = z') (h : ‖z' - z‖ < 1) : z' = z := by
  set F : ℤ[X] := X ^ (p ^ 2) - X
  have hF : ∀ x : ℤ_[p], F.aeval x = x ^ (p ^ 2) - x := fun x ↦ by
    simp only [aeval_sub, map_pow, aeval_X, F]
  have hd : ∀ x : ℤ_[p], ‖F.derivative.aeval x‖ = 1 := fun x ↦ by
    have hlt : ‖((p ^ 2 : ℕ) : ℤ_[p]) * x ^ (p ^ 2 - 1)‖ < 1 := by
      refine lt_of_le_of_lt (norm_mul_le _ _) ?_
      refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)) ?_
      rw [PadicInt.norm_lt_one_iff_dvd, Nat.cast_pow]
      exact dvd_pow_self _ two_ne_zero
    have : F.derivative.aeval x = ((p ^ 2 : ℕ) : ℤ_[p]) * x ^ (p ^ 2 - 1) - 1 := by
      simp only [derivative_sub, derivative_X_pow, Nat.cast_pow, derivative_X, aeval_sub, map_mul,
        map_pow, map_natCast, aeval_X, map_one, F]
    rw [this, ← norm_neg, neg_sub, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_one, norm_neg]; exact hlt.ne'), norm_one, norm_neg, max_eq_left hlt.le]
  obtain ⟨w, -, -, -, hu⟩ := hensels_lemma (F := F) (a := z)
    (by rw [hF, hz, sub_self, norm_zero, hd]; norm_num)
  rw [hd] at hu
  rw [hu z' (by rw [hF, hz', sub_self]) h,
    hu z (by rw [hF, hz, sub_self]) (by simp only [sub_self, norm_zero, zero_lt_one])]

/-- `ℚ_p` (trivial action) carries no `ℚ_{p^2}`-structure: `X^{p^2} − X` would split over `ℚ_p`
with `p^2` distinct roots, but its roots in `ℚ_p` are distinct mod `p` (Hensel), so at most `p`. -/
theorem not_hasUnramifiedStructure_two (G : Type) [Group G] [MulSemiringAction G Kbar]
    [SMulCommClass G ℚ_[p] Kbar] :
    ¬ HasUnramifiedStructure p Kbar 2 (FDRep.of (Representation.trivial ℚ_[p] G ℚ_[p])) := by
  classical
  rintro ⟨f, -⟩
  have hp := (Fact.out : p.Prime)
  let ev : Module.End ℚ_[p] ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p] :=
    AlgHom.ofLinearMap (LinearMap.applyₗ 1) rfl fun a b ↦ by
      change a (b 1) = a 1 * b 1
      conv_lhs => rw [show b 1 = b 1 • (1 : ℚ_[p]) by rw [smul_eq_mul, mul_one]]
      rw [map_smul, smul_eq_mul, mul_comm]
  let ψ : UnramifiedExt p Kbar 2 →ₐ[ℚ_[p]] ℚ_[p] := ev.comp f
  set P : ℚ_[p][X] := X ^ (p ^ 2) - X
  have hsplit : Splits P := by
    have h := (IsSplittingField.splits (UnramifiedExt p Kbar 2) P).map (ψ : _ →+* ℚ_[p])
    rwa [Polynomial.map_map, ψ.comp_algebraMap, Algebra.algebraMap_self, Polynomial.map_id] at h
  have hdeg : P.natDegree = p ^ 2 := FiniteField.X_pow_card_sub_X_natDegree_eq ℚ_[p]
    (Nat.one_lt_pow two_ne_zero hp.one_lt)
  have hP0 : P ≠ 0 := fun h ↦ by
    rw [h, natDegree_zero] at hdeg
    exact pow_ne_zero 2 hp.ne_zero hdeg.symm
  have hroot : ∀ x ∈ P.roots, x ^ (p ^ 2) = x := fun x hx ↦ by
    have := (mem_roots hP0).1 hx
    simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero, P] using this
  have hnodup : P.roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun x ↦ ?_
    rw [count_roots]
    by_contra hlt
    obtain ⟨hx, hdx⟩ := (one_lt_rootMultiplicity_iff_isRoot hP0).1 (not_le.1 hlt)
    have hxx : x ^ (p ^ 2) = x := by
      simpa only [IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero, P] using hx
    have hd : ((p ^ 2 : ℕ) : ℚ_[p]) * x ^ (p ^ 2 - 1) = 1 := by
      simpa only [Nat.cast_pow, derivative_sub, derivative_X_pow, map_pow, map_natCast,
        derivative_X, IsRoot.def, eval_sub, eval_mul, eval_pow, eval_natCast, eval_X, eval_one,
        sub_eq_zero, P] using hdx
    have hn1 : 1 ≤ p ^ 2 - 1 := by
      have := Nat.one_lt_pow two_ne_zero hp.one_lt; omega
    have hx0 : x ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by omega), mul_zero] at hd
      exact zero_ne_one hd
    have hmul : ((p ^ 2 : ℕ) : ℚ_[p]) * x = x := by
      have := congrArg (· * x) hd
      simp only [one_mul] at this
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos), hxx] at this
      exact this
    have hne : ((p ^ 2 : ℕ) : ℚ_[p]) ≠ 1 := by
      rw [Ne, ← Nat.cast_one, Nat.cast_inj]
      exact (Nat.one_lt_pow two_ne_zero hp.one_lt).ne'
    exact hne (mul_right_cancel₀ hx0 (hmul.trans (one_mul x).symm))
  have hcard : P.roots.toFinset.card = p ^ 2 := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots, hdeg]
  let red : ℚ_[p] → ZMod p := fun x ↦
    if h : ‖x‖ ≤ 1 then PadicInt.toZMod (⟨x, h⟩ : ℤ_[p]) else 0
  have hinj : Set.InjOn red P.roots.toFinset := by
    intro x hx y hy hxy
    have hx1 := hroot x (Multiset.mem_toFinset.1 hx)
    have hy1 := hroot y (Multiset.mem_toFinset.1 hy)
    have hxn := norm_le_one_of_pow_eq_self p x hx1
    have hyn := norm_le_one_of_pow_eq_self p y hy1
    simp only [red, dif_pos hxn, dif_pos hyn] at hxy
    have hker : (⟨y, hyn⟩ - ⟨x, hxn⟩ : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
      exact (map_sub PadicInt.toZMod _ _).trans (sub_eq_zero.2 hxy.symm)
    have hlt : ‖(⟨y, hyn⟩ - ⟨x, hxn⟩ : ℤ_[p])‖ < 1 :=
      PadicInt.mem_nonunits.1 ((IsLocalRing.mem_maximalIdeal _).1 hker)
    have := eq_of_pow_eq_self_of_norm_sub_lt p ⟨x, hxn⟩ ⟨y, hyn⟩
      (Subtype.ext ((PadicInt.coe_pow _ _).trans hx1))
      (Subtype.ext ((PadicInt.coe_pow _ _).trans hy1)) hlt
    exact (congrArg Subtype.val this).symm
  have hle : P.roots.toFinset.card ≤ p := by
    have := Finset.card_le_card_of_injOn red (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) hinj
    rwa [Finset.card_univ, ZMod.card] at this
  rw [hcard] at hle
  have : p < p ^ 2 := by
    have := hp.two_le; nlinarith
  omega

/-- If `r = 1` is the only `r ≥ 1` with a `ℚ_{p^r}`-structure, the reduced dimension is
`dim_{ℚ_p} V`. -/
theorem reducedDim_of_only_one {G : Type} [Group G] [MulSemiringAction G Kbar]
    [SMulCommClass G ℚ_[p] Kbar] (W : FDRep ℚ_[p] G)
    (h : ∀ r, 1 ≤ r → (HasUnramifiedStructure p Kbar r W ↔ r = 1)) :
    reducedDim p Kbar W = Module.finrank ℚ_[p] W := by
  have hS : {r | 1 ≤ r ∧ HasUnramifiedStructure p Kbar r W} = {1} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, hr⟩ ↦ (h r h1).1 hr, fun hr ↦ ⟨hr ▸ le_rfl, (h r (hr ▸ le_rfl)).2 hr⟩⟩
  rw [reducedDim, hS, csSup_singleton, Nat.div_one]

/-- If exactly `r = 1, 2` carry `ℚ_{p^r}`-structures, the reduced dimension is `dim V / 2` (the
largest `r`, not the smallest). -/
theorem reducedDim_of_le_two {G : Type} [Group G] [MulSemiringAction G Kbar]
    [SMulCommClass G ℚ_[p] Kbar] (W : FDRep ℚ_[p] G)
    (h : ∀ r, 1 ≤ r → (HasUnramifiedStructure p Kbar r W ↔ r ≤ 2)) :
    reducedDim p Kbar W = Module.finrank ℚ_[p] W / 2 := by
  have hS : {r | 1 ≤ r ∧ HasUnramifiedStructure p Kbar r W} = Set.Icc 1 2 := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨h1, hr⟩ ↦ ⟨h1, (h r h1).1 hr⟩, fun ⟨h1, hr⟩ ↦ ⟨h1, (h r h1).2 hr⟩⟩
  rw [reducedDim, hS, csSup_Icc (by norm_num)]

/-- The zero representation has reduced dimension `0`. -/
theorem reducedDim_zeroRep (G : Type) [Group G] [MulSemiringAction G Kbar]
    [SMulCommClass G ℚ_[p] Kbar] : reducedDim p Kbar (zeroRep p G) = 0 := by
  rw [reducedDim, Module.finrank_zero_of_subsingleton, Nat.zero_div]

end Unramified

end PotentiallySemistableAdmissibleSanity
