/-
A homomorphism that is an isomorphism on finite solvable quotients and has a system of rows has
a left inverse.
-/
import Canon.Lemmas.GroupAlgebra.FreeGroupMagnus
import Canon.Lemmas.GroupAlgebra.Augmentation
import Canon.Lemmas.TwistedAlexander.Detection.Criterion
import Canon.Lemmas.TwistedAlexander.Detection.Derivations
import Canon.Lemmas.TwistedAlexander.Detection.PResidualChain
import Canon.Lemmas.TwistedAlexander.Detection.ResiduallyPBiOrder
import Canon.Lemmas.TwistedAlexander.Detection.SurfaceAugmentation
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Nilpotent

/-!
# Retractions

Let `f : A → B` be a homomorphism of finitely generated groups that gives bijections on
homomorphisms to finite solvable groups and satisfies the two conditions at their kernels.  Let
`A` be residually `2` with torsion-free augmentation quotients and let maps of its subgroups of
finite index to `ℤ/2` lift to `ℤ`.  The quotient `G` of `B` by its `2`-residual receives `A`
injectively, is bi-orderable, and its stages of `2`-power index form a chain.  By the product
criterion the image of `A` is all of `G` as soon as some family that generates `B` with the image
of `A` is related to that image by a system of rows that spans and is solvable in every finite
solvable quotient; then `A` is a retract of `B`.  For free `A` the Fox rows of all words are such
a system, as derivations extend.

* `TwistedAlexanderB.Detection.exists_isPGroup_apply_ne_one`: free groups are residually `p`.
* `TwistedAlexanderB.Detection.eq_of_comp_eq`, `injective_of_bijective_comp`
* `TwistedAlexanderB.Detection.exists_leftInverse_of_mem_range`, `exists_leftInverse_of_system`,
  `exists_leftInverse_of_isSolvable`
-/

open MonoidAlgebra Group.GroupAlgebraCompletion

/-- The two conditions at a subgroup pass to the composite with an isomorphism. -/
theorem MonoidHom.sup_commutator_comp_mulEquiv {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (e : C ≃* A) (L : Subgroup B)
    (h : f.range ⊔ ⁅L, L⁆ = ⊤ ∧ ⁅L, L⁆.comap f ≤ ⁅L.comap f, L.comap f⁆) :
    (f.comp e.toMonoidHom).range ⊔ ⁅L, L⁆ = ⊤ ∧
      ⁅L, L⁆.comap (f.comp e.toMonoidHom) ≤
        ⁅L.comap (f.comp e.toMonoidHom), L.comap (f.comp e.toMonoidHom)⁆ := by
  refine ⟨?_, ?_⟩
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (show Function.Surjective e.toMonoidHom from
      e.surjective), ← MonoidHom.range_eq_map]
    exact h.1
  · rw [← Subgroup.comap_comap, ← Subgroup.comap_comap,
      Subgroup.comap_equiv_eq_map_symm' e, Subgroup.comap_equiv_eq_map_symm' e,
      ← Subgroup.map_commutator]
    exact Subgroup.map_mono h.2

namespace TwistedAlexanderB.Detection

/-- A finitely generated free group has a finite basis. -/
theorem exists_mulEquiv_freeGroup_fin (A : Type) [Group A] [IsFreeGroup A] [Group.FG A] :
    ∃ k, Nonempty (FreeGroup (Fin k) ≃* A) := by
  classical
  let X := IsFreeGroup.Generators A
  have := TwistedAlexanderB.finite_monoidHom A (Multiplicative (ZMod 2))
  let c : X → (A →* Multiplicative (ZMod 2)) := fun i =>
    IsFreeGroup.lift fun j => Multiplicative.ofAdd (if j = i then 1 else 0)
  have hc : Function.Injective c := fun i j hij => by
    have h := DFunLike.congr_fun hij (IsFreeGroup.of i)
    simp only [c, IsFreeGroup.lift_of, if_true] at h
    by_contra hne
    rw [if_neg hne] at h
    exact one_ne_zero (α := ZMod 2) (congrArg Multiplicative.toAdd h)
  have : Finite X := Finite.of_injective c hc
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  exact ⟨k, ⟨(FreeGroup.freeGroupCongr e.symm).trans (IsFreeGroup.toFreeGroup A).symm⟩⟩

/-- Homomorphisms of a free group to `ℤ/q` lift to `ℤ`. -/
theorem exists_lift_int {L : Type*} [Group L] [IsFreeGroup L] {q : ℕ}
    (χ : L →* Multiplicative (ZMod q)) :
    ∃ Θ : L →* Multiplicative ℤ,
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod q))).comp Θ = χ := by
  choose z hz using fun i => ZMod.intCast_surjective (χ (IsFreeGroup.of i)).toAdd
  exact ⟨IsFreeGroup.lift fun i => Multiplicative.ofAdd (z i),
    IsFreeGroup.ext_hom fun i => by simp [hz]⟩

/-- **Free groups are residually `p`.** -/
theorem exists_isPGroup_apply_ne_one {A : Type} [Group A] [IsFreeGroup A] [Group.FG A] (p : ℕ)
    [hp : Fact p.Prime] {a : A} (ha : a ≠ 1) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (σ : A →* P), IsPGroup p P ∧ σ a ≠ 1 := by
  obtain ⟨k, ⟨e⟩⟩ := exists_mulEquiv_freeGroup_fin A
  obtain ⟨w, rfl⟩ := e.surjective a
  obtain ⟨m, v, hv, hne⟩ := GroupAlgebra.dimSeparated_freeGroup (Fin k) w
    fun h => ha (by rw [h, map_one])
  set c := v w - v 1 with hc
  have hc0 : c ≠ 0 := sub_ne_zero.2 hne
  set j := c.natAbs with hj
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have := finite_level (A := FreeGroup (Fin k)) (p ^ j) m
  let σ : FreeGroup (Fin k) →* (Level (ZMod (p ^ j)) (FreeGroup (Fin k)) m)ˣ :=
    ((toLevel (FreeGroup (Fin k)) (p ^ j) m).toMonoidHom.comp
      (MonoidAlgebra.of ℤ (FreeGroup (Fin k)))).toHomUnits
  refine ⟨σ.range, inferInstance, inferInstance, σ.rangeRestrict.comp e.symm.toMonoidHom,
    isPGroup_range_toLevel p m j, fun h => ?_⟩
  have h1 : σ w = 1 := by simpa using congrArg Subtype.val h
  have h0 : toLevel (FreeGroup (Fin k)) (p ^ j) m (single w 1 - 1) = 0 := by
    rw [map_sub, RingHom.map_one, sub_eq_zero]
    exact congrArg Units.val h1
  obtain ⟨y, hy, d, hd⟩ := toLevel_eq_zero_iff.1 h0
  have hy' : GroupAlgebra.linExt v y = 0 := hv y (by
    rw [← MonoidAlgebra.augmentationIdeal_pow_restrictScalars]
    exact hy)
  have hdvd : ((p ^ j : ℕ) : ℤ) ∣ c := by
    have h2 := congrArg (GroupAlgebra.linExt v) hd
    rw [MonoidAlgebra.one_def, map_sub, map_add, GroupAlgebra.linExt_single,
      GroupAlgebra.linExt_single, one_smul, one_smul, hy', zero_add, map_zsmul] at h2
    exact ⟨_, h2⟩
  refine hc0 (Int.eq_zero_of_abs_lt_dvd hdvd ?_)
  rw [Int.abs_eq_natAbs, ← hj]
  exact_mod_cast Nat.lt_pow_self hp.out.one_lt

variable {A B : Type} [Group A] [Group B] (f : A →* B)
  (hbij : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S],
    Function.Bijective fun β : B →* S => β.comp f)

include hbij

/-- Homomorphisms into a residually `2` group are determined by their composites with `f`. -/
theorem eq_of_comp_eq {C : Type} [Group C]
    (hC : ∀ c : C, c ≠ 1 → ∃ (P : Type) (_ : Group P) (_ : Finite P) (σ : C →* P),
      IsPGroup 2 P ∧ σ c ≠ 1)
    {r s : B →* C} (h : r.comp f = s.comp f) : r = s := by
  ext b
  by_contra hne
  obtain ⟨P, _, _, σ, hP, hσ⟩ :=
    hC _ (show (r b)⁻¹ * s b ≠ 1 from fun e => hne (inv_mul_eq_one.1 e))
  have := hP.isNilpotent
  refine hσ ?_
  rw [map_mul, map_inv, inv_mul_eq_one]
  exact DFunLike.congr_fun ((hbij P).1 (show (σ.comp r).comp f = (σ.comp s).comp f by
    rw [MonoidHom.comp_assoc, MonoidHom.comp_assoc, h])) b

/-- A homomorphism of a residually `2` group that gives bijections on homomorphisms to finite
solvable groups is injective. -/
theorem injective_of_bijective_comp
    (hA : ∀ a : A, a ≠ 1 → ∃ (P : Type) (_ : Group P) (_ : Finite P) (σ : A →* P),
      IsPGroup 2 P ∧ σ a ≠ 1) : Function.Injective f :=
  (injective_iff_map_eq_one f).2 fun a ha => by
    by_contra hne
    obtain ⟨P, _, _, σ, hP, hσ⟩ := hA a hne
    have := hP.isNilpotent
    obtain ⟨β, hβ⟩ := (hbij P).2 σ
    exact hσ (by rw [← hβ]; exact (congrArg β ha).trans β.map_one)

variable [Group.FG B]
  (hcond : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S] (β : B →* S),
    f.range ⊔ ⁅β.ker, β.ker⁆ = ⊤ ∧ ⁅β.ker, β.ker⁆.comap f ≤ ⁅β.ker.comap f, β.ker.comap f⁆)

omit hbij in
include hcond in
/-- The preimage in `B` of a stage of the residual quotient has its abelianisation that of its
preimage in `A`, and every coset of it meets the image of `A`. -/
theorem bijective_abelianization_pStage (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    Function.Bijective (Abelianization.map (f.subgroupComap
      ((pStage p (B ⧸ pResidual p B) n).comap (QuotientGroup.mk' (pResidual p B))))) ∧
    ∀ c : (B ⧸ pResidual p B) ⧸ pStage p (B ⧸ pResidual p B) n,
      ∃ a : A, ((f a : B ⧸ pResidual p B) : (B ⧸ pResidual p B) ⧸ _) = c := by
  let q := QuotientGroup.mk' (pResidual p B)
  let L' := (pStage p (B ⧸ pResidual p B) n).comap q
  obtain ⟨m, hm⟩ := exists_index_pStage_dvd (p := p) (G := B ⧸ pResidual p B) n
  have hm' : L'.index ∣ p ^ m := by
    rwa [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have : L'.FiniteIndex := ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero m hp.out.ne_zero) hm'⟩
  have hP : IsPGroup p (B ⧸ L') := by
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp.out).1 hm'
    exact IsPGroup.of_card (Subgroup.index_eq_card L' ▸ hi)
  have := hP.isNilpotent
  have hc := hcond (B ⧸ L') (QuotientGroup.mk' L')
  rw [QuotientGroup.ker_mk'] at hc
  refine ⟨((MonoidHom.sup_commutator_eq_top_and_comap_le_iff f L').1 hc).2, fun c => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
  have hb : b ∈ f.range ⊔ ⁅L', L'⁆ := hc.1 ▸ Subgroup.mem_top b
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at hb
  obtain ⟨_, ⟨a, rfl⟩, k, hk, rfl⟩ := hb
  refine ⟨a, QuotientGroup.eq.2 ?_⟩
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, inv_mul_cancel_left]
  exact Subgroup.commutator_le_self L' hk

omit hbij in
include hcond in
/-- Maps to `ℤ` of the preimage in `A` of a stage of the residual quotient extend to the stage. -/
theorem exists_hom_pStage (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
    (Θ₀ : ((pStage p (B ⧸ pResidual p B) n).comap (QuotientGroup.mk' (pResidual p B))).comap f →*
      Multiplicative ℤ) :
    ∃ Θ : pStage p (B ⧸ pResidual p B) n →* Multiplicative ℤ,
      ∀ a, Θ₀ a = Θ ⟨QuotientGroup.mk' (pResidual p B) (f a), a.2⟩ := by
  let q := QuotientGroup.mk' (pResidual p B)
  let L' := (pStage p (B ⧸ pResidual p B) n).comap q
  obtain ⟨m, hm⟩ := exists_index_pStage_dvd (p := p) (G := B ⧸ pResidual p B) n
  have hm' : L'.index ∣ p ^ m := by
    rwa [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
  let ab := MulEquiv.ofBijective _ (bijective_abelianization_pStage f hcond p n).1
  let Θ₁ : L' →* Multiplicative ℤ :=
    ((Abelianization.lift Θ₀).comp ab.symm.toMonoidHom).comp Abelianization.of
  let q' : L' →* pStage p (B ⧸ pResidual p B) n := q.subgroupComap _
  have hsurj : Function.Surjective q' := fun x => by
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (pResidual p B) x.1
    exact ⟨⟨b, show q b ∈ _ from hb ▸ x.2⟩, Subtype.ext hb⟩
  have hker : q'.ker ≤ Θ₁.ker := fun x hx =>
    hom_apply_eq_one_of_mem_pResidual hm' Θ₁
      ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val (MonoidHom.mem_ker.1 hx)))
  refine ⟨q'.liftOfSurjective hsurj ⟨Θ₁, hker⟩, fun a => ?_⟩
  refine (?_ : _ = _).trans
    (MonoidHom.liftOfRightInverse_comp_apply q' _ _ ⟨Θ₁, hker⟩ (f.subgroupComap L' a)).symm
  have e : Abelianization.of (f.subgroupComap L' a) = ab (Abelianization.of a) :=
    (Abelianization.map_of _ _).symm
  simp [Θ₁, e]

omit hbij in
include hcond in
/-- Maps of the stages of the residual quotient to `ℤ/p` lift to `ℤ`. -/
theorem exists_lift_pStage (p : ℕ) [hp : Fact p.Prime]
    (hlift : ∀ (L : Subgroup A) [L.Normal] [L.FiniteIndex] (χ : L →* Multiplicative (ZMod p)),
      ∃ Θ : L →* Multiplicative ℤ,
        (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod p))).comp Θ = χ) (n : ℕ)
    (χ : pStage p (B ⧸ pResidual p B) n →* Multiplicative (ZMod p)) :
    ∃ Θ : pStage p (B ⧸ pResidual p B) n →* Multiplicative ℤ,
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod p))).comp Θ = χ := by
  let q := QuotientGroup.mk' (pResidual p B)
  let L' := (pStage p (B ⧸ pResidual p B) n).comap q
  have : L'.FiniteIndex :=
    ⟨by
      rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
      exact (finiteIndex_pStage (p := p) (G := B ⧸ pResidual p B) n).index_ne_zero⟩
  have : (L'.comap f).FiniteIndex := by
    rw [← QuotientGroup.ker_mk' L', MonoidHom.comap_ker]
    infer_instance
  let q' : L' →* pStage p (B ⧸ pResidual p B) n := q.subgroupComap _
  obtain ⟨Θ₀, hΘ₀⟩ := hlift (L'.comap f) ((χ.comp q').comp (f.subgroupComap L'))
  obtain ⟨Θ, hΘ⟩ := exists_hom_pStage f hcond p n Θ₀
  refine ⟨Θ, MonoidHom.ext fun x => ?_⟩
  obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective (pResidual p B) x.1
  let y : L' := ⟨b, show q b ∈ _ from hb ▸ x.2⟩
  rw [← (Subtype.ext hb : q' y = x)]
  obtain ⟨z, hz⟩ := (bijective_abelianization_pStage f hcond p n).1.2 (Abelianization.of y)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
  let σ := ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod p))).comp Θ).comp q'
  have hy : Abelianization.of y = Abelianization.of (f.subgroupComap L' a) :=
    hz.symm.trans (Abelianization.map_of _ _)
  have e1 := congrArg (Abelianization.lift σ) hy
  have e2 := congrArg (Abelianization.lift (χ.comp q')) hy
  simp only [Abelianization.lift_apply_of] at e1 e2
  show σ y = (χ.comp q') y
  rw [e1, e2]
  show AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod p)) (Θ ⟨q (f a), a.2⟩) = _
  rw [← hΘ]
  exact DFunLike.congr_fun hΘ₀ a

include hcond in
/-- **The retraction.**  A homomorphism of a residually `2` group with liftable characters and
torsion-free augmentation quotients that gives bijections on homomorphisms to finite solvable
groups and satisfies the conditions at their kernels has a left inverse if some family generating
`B` with its image goes into that image in the quotient by the residual, a bi-orderable group
with a chain. -/
theorem exists_leftInverse_of_mem_range [Group.FG A]
    (hA : ∀ a : A, a ≠ 1 → ∃ (P : Type) (_ : Group P) (_ : Finite P) (σ : A →* P),
      IsPGroup 2 P ∧ σ a ≠ 1)
    (hlift : ∀ (L : Subgroup A) [L.Normal] [L.FiniteIndex] (χ : L →* Multiplicative (ZMod 2)),
      ∃ Θ : L →* Multiplicative ℤ,
        (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp Θ = χ)
    (htf : ∀ (n : ℕ) (m : ℤ) (x : MonoidAlgebra ℤ A),
      m ≠ 0 → m • x ∈ augIdeal ℤ A ^ n → x ∈ augIdeal ℤ A ^ n)
    {n : Type*} (x : n → B) (hgen : f.range ⊔ Subgroup.closure (Set.range x) = ⊤)
    (hmem : Group.BiOrderable (B ⧸ pResidual 2 B) →
      VirtualFibring.IsChain (pStage 2 (B ⧸ pResidual 2 B)) →
        ∀ j, QuotientGroup.mk' (pResidual 2 B) (x j) ∈
          ((QuotientGroup.mk' (pResidual 2 B)).comp f).range) :
    ∃ r : B →* A, r.comp f = MonoidHom.id A := by
  classical
  let R := pResidual 2 B
  let q := QuotientGroup.mk' R
  let g : A →* B ⧸ R := q.comp f
  have hinj : Function.Injective g := (injective_iff_map_eq_one _).2 fun a ha => by
    by_contra hne
    obtain ⟨P, _, _, σ, hP, hσ⟩ := hA a hne
    have := hP.isNilpotent
    obtain ⟨β, hβ⟩ := (hbij P).2 σ
    refine hσ ?_
    rw [← hβ]
    exact pResidual_le_ker hP β ((QuotientGroup.eq_one_iff _).1 ha)
  have hres : ∀ x : B ⧸ R, x ≠ 1 → ∃ (P : Type) (_ : Group P) (_ : Finite P) (β : B ⧸ R →* P),
      IsPGroup 2 P ∧ β x ≠ 1 := fun x hx => by
    rw [Ne, ← Subgroup.mem_bot, ← pResidual_quotient_eq_bot (p := 2) (G := B), pResidual,
      Subgroup.mem_iInf] at hx
    obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [pStage, Subgroup.mem_iInf] at hi
    obtain ⟨⟨K, hK, hKi⟩, hxK⟩ := not_forall.1 hi
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hKi
    have : K.FiniteIndex := ⟨by rw [hj]; exact pow_ne_zero _ two_ne_zero⟩
    exact ⟨(B ⧸ R) ⧸ K, inferInstance, inferInstance, QuotientGroup.mk' K,
      IsPGroup.of_card (Subgroup.index_eq_card K ▸ hj),
      fun h => hxK ((QuotientGroup.eq_one_iff x).1 h)⟩
  have hbijG : ∀ (P : Type) [Group P] [Finite P], IsPGroup 2 P →
      Function.Bijective fun β : B ⧸ R →* P => β.comp g := fun P _ _ hP => by
    have := hP.isNilpotent
    refine ⟨fun β β' h => ?_, fun σ => ?_⟩
    · refine MonoidHom.ext fun x => ?_
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective R x
      exact DFunLike.congr_fun ((hbij P).1 (show (β.comp q).comp f = (β'.comp q).comp f from h)) b
    · obtain ⟨β, hβ⟩ := (hbij P).2 σ
      exact ⟨QuotientGroup.lift R β (pResidual_le_ker hP β), hβ⟩
  have hbi : Group.BiOrderable (B ⧸ R) := biOrderable_of_bijective_comp g 2 hbijG hres htf
  have hch : VirtualFibring.IsChain (pStage 2 (B ⧸ R)) :=
    isChain_pStage pResidual_quotient_eq_bot fun n χ => exists_lift_pStage f hcond 2 hlift n χ
  have hsurj : Function.Surjective g := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← Subgroup.map_top_of_surjective q
      (QuotientGroup.mk'_surjective R), ← hgen, Subgroup.map_sup, MonoidHom.map_closure, sup_le_iff,
      Subgroup.closure_le]
    refine ⟨(MonoidHom.map_range q f).le, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact hmem hbi hch j
  exact ⟨(MulEquiv.ofBijective g ⟨hinj, hsurj⟩).symm.toMonoidHom.comp q,
    MonoidHom.ext fun a => (MulEquiv.ofBijective g ⟨hinj, hsurj⟩).symm_apply_apply a⟩

include hcond in
/-- The retraction from a system of rows to the image that spans and is solvable in finite
solvable quotients. -/
theorem exists_leftInverse_of_system [Group.FG A]
    (hA : ∀ a : A, a ≠ 1 → ∃ (P : Type) (_ : Group P) (_ : Finite P) (σ : A →* P),
      IsPGroup 2 P ∧ σ a ≠ 1)
    (hlift : ∀ (L : Subgroup A) [L.Normal] [L.FiniteIndex] (χ : L →* Multiplicative (ZMod 2)),
      ∃ Θ : L →* Multiplicative ℤ,
        (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp Θ = χ)
    (htf : ∀ (n : ℕ) (m : ℤ) (x : MonoidAlgebra ℤ A),
      m ≠ 0 → m • x ∈ augIdeal ℤ A ^ n → x ∈ augIdeal ℤ A ^ n)
    {n l κ : Type*} [Fintype n] [DecidableEq n] [Fintype l] (x : n → B) (a : l → A)
    (hgen : f.range ⊔ Subgroup.closure (Set.range x) = ⊤)
    (ρ : Matrix κ n (MonoidAlgebra ℤ B)) (P : Matrix κ l (MonoidAlgebra ℤ B))
    (hrel : ∀ r, ∑ j, ρ r j * (single (x j) 1 - 1) = ∑ i, P r i * (single (f (a i)) 1 - 1))
    (hspan : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S] (β : B →* S) (j : n),
      (Pi.single j 1 : n → MonoidAlgebra ℤ S) ∈
        Submodule.span (MonoidAlgebra ℤ S) (Set.range fun r i => mapDomainRingHom ℤ β (ρ r i)))
    (hsolve : ∀ (S : Type) [Group S] [Finite S] [Group.IsSolvable S] (β : B →* S) (i : l),
      ∃ w : n → MonoidAlgebra ℤ S, ∀ r,
        ∑ j, mapDomainRingHom ℤ β (ρ r j) * w j = mapDomainRingHom ℤ β (P r i)) :
    ∃ r : B →* A, r.comp f = MonoidHom.id A := by
  classical
  refine exists_leftInverse_of_mem_range f hbij hcond hA hlift htf x hgen fun hbi hch j => ?_
  let R := pResidual 2 B
  let q := QuotientGroup.mk' R
  let g : A →* B ⧸ R := q.comp f
  let φ := mapDomainRingHom ℤ q
  have hφ : ∀ b : B, φ (single b 1 - 1) = single (q b) 1 - 1 := fun b => by
    rw [map_sub, map_one]
    simp [φ]
  have hcomp : ∀ {S : Type} [Group S] (β : B ⧸ R →* S) (z : MonoidAlgebra ℤ B),
      mapDomainRingHom ℤ β (φ z) = mapDomainRingHom ℤ (β.comp q) z := fun β z => by
    rw [mapDomainRingHom_comp]
    rfl
  refine (Subgroup.closure_le _).2 ?_ (mem_closure_of_biOrderable hbi hch pStage_zero
    (fun i => finiteIndex_pStage i) (fun i => ⟨i, derivedSeries_le_pStage i⟩) (q ∘ x)
    (fun i => g (a i)) (ρ.map φ) (P.map φ)
    (fun r => by simpa [map_sum, hφ, g] using congrArg φ (hrel r))
    (fun S _ _ _ β j => by simpa [hcomp] using hspan S (β.comp q) j)
    (fun S _ _ _ β i => by simpa [hcomp] using hsolve S (β.comp q) i) j)
  rintro _ ⟨i, rfl⟩
  exact ⟨a i, rfl⟩

include hcond in
/-- **The retraction onto a free group.**  A homomorphism from a free group that gives bijections
on homomorphisms to finite solvable groups and satisfies the two conditions at their kernels has
a left inverse. -/
theorem exists_leftInverse_of_isSolvable {k : ℕ} (e : FreeGroup (Fin k) ≃* A) :
    ∃ r : B →* A, r.comp f = MonoidHom.id A := by
  classical
  have : IsFreeGroup A := IsFreeGroup.ofMulEquiv e
  have : Group.FG A := Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  obtain ⟨N, x', hgen⟩ : ∃ (N : ℕ) (x' : Fin N → B), Subgroup.closure (Set.range x') = ⊤ := by
    obtain ⟨S, hS⟩ := Group.fg_def.1 (inferInstance : Group.FG B)
    refine ⟨S.card, fun i => S.equivFin.symm i, ?_⟩
    rw [Set.range_comp' Subtype.val S.equivFin.symm, Equiv.range_eq_univ, Set.image_univ,
      Subtype.range_val]
    exact hS
  let f' : FreeGroup (Fin k) →* B := f.comp e.toMonoidHom
  have hA := fun a ha => exists_isPGroup_apply_ne_one (A := A) 2 (a := a) ha
  have hf' : Function.Injective f' := (injective_of_bijective_comp f hbij hA).comp e.injective
  have hne : ∀ i, f' (FreeGroup.of i) ≠ 1 := fun i h =>
    FreeGroup.of_ne_one i (hf' (h.trans (map_one f').symm))
  have hofinj : ∀ {i l}, f' (FreeGroup.of i) = f' (FreeGroup.of l) → i = l := fun h =>
    FreeGroup.of_injective (hf' h)
  let κ := {w : FreeGroup (Fin N) //
    (∃ l, FreeGroup.lift x' w = f' (FreeGroup.of l)) ∨ FreeGroup.lift x' w = 1}
  let q := MonoidHom.id B
  let ρ : Matrix κ (Fin N) (MonoidAlgebra ℤ B) := fun r j => foxRow (q ∘ x') r.1 j
  let P : Matrix κ (Fin k) (MonoidAlgebra ℤ B) := fun r i =>
    if FreeGroup.lift x' r.1 = f' (FreeGroup.of i) then 1 else 0
  have hcond' := fun (S : Type) (_ : Group S) (_ : Finite S) (_ : Group.IsSolvable S)
    (β : B →* S) => f.sup_commutator_comp_mulEquiv e _ (hcond S (β.comp q))
  refine exists_leftInverse_of_system f hbij hcond hA (fun L _ _ χ => exists_lift_int χ)
    (fun n => mem_augIdeal_pow_of_zsmul_mem_of_leftInverse e.symm.toMonoidHom e.toMonoidHom
      e.apply_symm_apply (mem_augIdeal_pow_of_zsmul_mem_free k n))
    x' (fun i => e (FreeGroup.of i)) (by rw [hgen, sup_top_eq]) ρ P (fun r => ?_)
    (fun S _ _ _ β j => ?_) (fun S _ _ _ β i => ?_)
  · refine (sum_foxRow_mul_sub_one x' r.1).trans ?_
    rcases r.2 with ⟨l, hl⟩ | h1
    · rw [Finset.sum_eq_single l (fun i _ hi => ?_) (by simp)]
      · simp [P, hl, f']
      · rw [show P r i = 0 from if_neg fun h => hi (hofinj (h.symm.trans hl)), zero_mul]
    · rw [h1, ← MonoidAlgebra.one_def, sub_self]
      exact (Finset.sum_eq_zero fun i _ => by
        rw [show P r i = 0 from if_neg fun h => hne i (h.symm.trans h1), zero_mul]).symm
  · obtain ⟨h₁, h₂⟩ := hcond' S inferInstance inferInstance inferInstance β
    refine Submodule.span_mono ?_ (single_mem_span_foxRow f' q x' hgen h₁ j)
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  · obtain ⟨h₁, h₂⟩ := hcond' S inferInstance inferInstance inferInstance β
    obtain ⟨v, hv⟩ := exists_derivation f' q x' h₁ h₂ i
    refine ⟨v, fun r => ?_⟩
    rcases r.2 with ⟨l, hl⟩ | h1
    · rw [(hv r.1).1 l hl]
      simp only [P, hl]
      by_cases h : l = i
      · simp [h]
      · rw [if_neg h, if_neg fun e => h (hofinj e), map_zero]
    · rw [(hv r.1).2 h1, show P r i = 0 from if_neg fun h => hne i (h.symm.trans h1), map_zero]

end TwistedAlexanderB.Detection
