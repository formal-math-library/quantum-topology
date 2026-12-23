/-
The free group of a bordered base and its lift to the trivial bordered fibration.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Malnormal
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Split
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Squares
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.NotFree
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# The base of a horizontal vertex

The group of a base with boundary is the orbifold group with all orders zero.  It is a retract of
the group of the bordered fibration without cones, hence free, without torsion, and with
malnormal boundary circles over a large base.  Its automorphisms that keep the character and the
circles are those of the bordered group that fix the fibre.

## Main definitions

* `LowDimensionalTopology.Fibred.HorizontalBase`, `LowDimensionalTopology.Fibred.basePeriph`.
* `LowDimensionalTopology.Fibred.baseQuot`, `LowDimensionalTopology.Fibred.baseSection`.

## Main results

* `LowDimensionalTopology.Fibred.eq_and_mem_of_conj_basePeriph`,
  `LowDimensionalTopology.Fibred.exists_not_commute_sq_base`, `LowDimensionalTopology.Fibred.isFreeGroup_base`.
* `LowDimensionalTopology.Fibred.exists_invariants_baseEquiv`, `LowDimensionalTopology.Fibred.exists_baseEquiv`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

variable {ε ε' : Bool} {g g' n n' : ℕ}

/-- The group of a base with `n` boundary circles. -/
abbrev HorizontalBase (ε : Bool) (g n : ℕ) : Type :=
  OrbifoldGroup ε g fun _ : Fin (0 + n) => 0

/-- The orientation character of the base. -/
abbrev baseChar : HorizontalBase ε g n →* ℤˣ := orbifoldSign ε g _

/-- A boundary circle of the base. -/
def basePeriph (j : Fin n) : HorizontalBase ε g n := PresentedGroup.of (cone (Fin.natAdd 0 j))

/-- The group of the bordered fibration without cones over the base. -/
abbrev BaseLift (ε : Bool) (g n : ℕ) : Type :=
  BorderedGroup ε g n (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → ℤ)

/-- The map of the bordered group onto the base. -/
def baseQuot : BaseLift ε g n →* HorizontalBase ε g n :=
  PresentedGroup.toGroup (f := fun a => a.elim 1 PresentedGroup.of) (by
    rintro W (⟨a, rfl⟩ | rfl | ⟨i, -⟩)
    · simp [fibreGen]
    · exact (toOrbifoldWord_liftWord _).trans
        (PresentedGroup.one_of_mem (Set.mem_insert _ _))
    · exact i.elim0)

/-- The section of the base in the bordered group. -/
def baseSection : HorizontalBase ε g n →* BaseLift ε g n :=
  PresentedGroup.toGroup (f := fun a => PresentedGroup.of (some a)) (by
    rintro W (rfl | ⟨i, rfl⟩)
    · exact (DFunLike.congr_fun (FreeGroup.ext_hom
        (FreeGroup.lift fun a => (PresentedGroup.of (some a) : BaseLift ε g n))
        ((PresentedGroup.mk _).comp liftWord) fun a => by
          simp [liftWord, PresentedGroup.of]) _).trans mk_liftWord_baseWord
    · simp [coneWord])

/-- The fibre goes to one. -/
theorem baseQuot_fibre : baseQuot (fibre : BaseLift ε g n) = 1 := PresentedGroup.toGroup.of _

/-- The circles go to the circles. -/
theorem baseQuot_periph (j : Fin n) :
    baseQuot (periph j : BaseLift ε g n) = basePeriph j :=
  PresentedGroup.toGroup.of _

/-- The section of a circle. -/
theorem baseSection_periph (j : Fin n) :
    baseSection (basePeriph j : HorizontalBase ε g n) = periph j :=
  PresentedGroup.toGroup.of _

/-- The section is a section. -/
theorem baseQuot_section (x : HorizontalBase ε g n) : baseQuot (baseSection x) = x :=
  DFunLike.congr_fun (PresentedGroup.ext (φ := baseQuot.comp baseSection)
    (ψ := MonoidHom.id _) fun a => by
      rw [MonoidHom.comp_apply, baseSection, PresentedGroup.toGroup.of, baseQuot,
        PresentedGroup.toGroup.of]
      rfl) x

/-- The section keeps the character. -/
theorem sign_baseSection (x : HorizontalBase ε g n) : sign (baseSection x) = baseChar x :=
  DFunLike.congr_fun (PresentedGroup.ext (φ := sign.comp baseSection) (ψ := baseChar) fun a => by
    rw [MonoidHom.comp_apply, baseSection, PresentedGroup.toGroup.of, sign_of]
    exact (PresentedGroup.toGroup.of _).symm) x

/-- The circles keep the orientation. -/
theorem baseChar_periph (j : Fin n) :
    baseChar (basePeriph j : HorizontalBase ε g n) = 1 := by
  rw [← sign_baseSection, baseSection_periph, sign_periph]

/-- A homomorphism that kills the fibre is known on the section. -/
theorem eq_of_fibre_eq_one {G : Type*} [Group G] (θ : BaseLift ε g n →* G) (hθ : θ fibre = 1)
    (x : BaseLift ε g n) : θ (baseSection (baseQuot x)) = θ x := by
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := θ.comp (baseSection.comp baseQuot))
    (ψ := θ) fun a => ?_) x
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, baseQuot, PresentedGroup.toGroup.of]
  cases a with
  | none => rw [Option.elim_none, map_one, map_one]; exact hθ.symm
  | some a => rw [Option.elim_some, baseSection, PresentedGroup.toGroup.of]

/-- An element over the neutral element of the base is a power of the fibre. -/
theorem mem_zpowers_of_baseQuot_eq_one {x : BaseLift ε g n} (h : baseQuot x = 1) :
    x ∈ Subgroup.zpowers (fibre : BaseLift ε g n) := by
  have := normal_zpowers_fibre_bordered (ε := ε) (g := g) (n := n)
    (α := (Fin.elim0 : Fin 0 → ℕ)) (β := (Fin.elim0 : Fin 0 → ℤ))
  have e := eq_of_fibre_eq_one (QuotientGroup.mk' (Subgroup.zpowers (fibre : BaseLift ε g n)))
    ((QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)) x
  rw [h, map_one, map_one] at e
  exact (QuotientGroup.eq_one_iff x).1 e.symm

/-- **The base has no torsion.** -/
theorem eq_one_of_isOfFinOrder_base (hn : 0 < n) {x : HorizontalBase ε g n}
    (hx : IsOfFinOrder x) : x = 1 := by
  rw [← baseQuot_section x, SeifertBordered.eq_one_of_isOfFinOrder hn (fun i => i.elim0)
    (fun i => i.elim0) (baseSection.isOfFinOrder hx), map_one]

variable (hL : IsLarge ε g n (Fin.elim0 : Fin 0 → ℕ))
include hL

/-- A power of a circle is trivial only with exponent zero. -/
theorem basePeriph_zpow_eq_one {j : Fin n} {p : ℤ}
    (h : (basePeriph j : HorizontalBase ε g n) ^ p = 1) : p = 0 := by
  have h' := congrArg baseSection h
  rw [map_zpow, baseSection_periph, map_one] at h'
  exact (periph_fibre_zpow_eq_one (fun i => i.elim0) (Or.inr hL) (q := 0) (by simpa using h')).1

/-- **The circles of a large base are malnormal.** -/
theorem eq_and_mem_of_conj_basePeriph {j k : Fin n} {b : HorizontalBase ε g n} {p q : ℤ}
    (hp : p ≠ 0) (h : b * basePeriph j ^ p * b⁻¹ = basePeriph k ^ q) :
    j = k ∧ b ∈ Subgroup.zpowers (basePeriph j) := by
  have h' := congrArg baseSection h
  simp only [map_mul, map_inv, map_zpow, baseSection_periph] at h'
  obtain ⟨hjk, hb⟩ := eq_and_mem_of_conj_periph hL (q := 0) (k := k) hp
    (b := baseSection b) (by
      rw [zpow_zero, mul_one, h']
      exact mem_peripheralSubgroup.2 ⟨q, 0, by simp⟩)
  obtain ⟨a, c, hac⟩ := mem_peripheralSubgroup.1 hb
  refine ⟨hjk, a, ?_⟩
  have := congrArg baseQuot hac
  rw [map_mul, map_zpow, map_zpow, baseQuot_periph, baseQuot_fibre, one_zpow, mul_one,
    baseQuot_section] at this
  exact this

/-- A large base is not generated by one circle. -/
theorem exists_notMem_zpowers_basePeriph (j : Fin n) :
    ∃ b : HorizontalBase ε g n, b ∉ Subgroup.zpowers (basePeriph j) := by
  by_contra! hall
  obtain ⟨a, b, hab⟩ := hL.exists_not_commute_sq (β := (Fin.elim0 : Fin 0 → ℤ))
  have key : ∀ x : BaseLift ε g n, ∃ p q : ℤ, periph j ^ p * fibre ^ q = x := fun x => by
    obtain ⟨p, hp⟩ := Subgroup.mem_zpowers_iff.1 (hall (baseQuot x))
    obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1
      (mem_zpowers_of_baseQuot_eq_one (x := (periph j ^ p)⁻¹ * x) (by
        rw [map_mul, map_inv, map_zpow, baseQuot_periph, hp, inv_mul_cancel]))
    exact ⟨p, q, by rw [hq, mul_inv_cancel_left]⟩
  have hc := commute_periph_fibre (ε := ε) (g := g) (α := (Fin.elim0 : Fin 0 → ℕ))
    (β := (Fin.elim0 : Fin 0 → ℤ)) j
  obtain ⟨p, q, hpq⟩ := key (a * a)
  obtain ⟨p', q', hpq'⟩ := key (b * b)
  rw [← hpq, ← hpq'] at hab
  exact hab (((Commute.zpow_zpow_self _ _ _).mul_right (hc.zpow_zpow _ _)).mul_left
    ((hc.symm.zpow_zpow _ _).mul_right (Commute.zpow_zpow_self _ _ _)))

/-- **Two squares of a large base do not commute.** -/
theorem exists_not_commute_sq_base : ∃ a b : HorizontalBase ε g n, ¬ Commute (a * a) (b * b) := by
  let j : Fin n := ⟨0, hL.bordered⟩
  obtain ⟨b, hb⟩ := exists_notMem_zpowers_basePeriph hL j
  refine ⟨basePeriph j, b * basePeriph j * b⁻¹, fun hc => hb ?_⟩
  set c := (basePeriph j : HorizontalBase ε g n)
  have h2 : b * c * b⁻¹ * (b * c * b⁻¹) = b * c ^ (2 : ℤ) * b⁻¹ := by rw [zpow_two]; group
  rw [h2] at hc
  have e : b * c ^ (2 : ℤ) * b⁻¹ * c ^ (2 : ℤ) * (b * c ^ (2 : ℤ) * b⁻¹)⁻¹ = c ^ (2 : ℤ) := by
    rw [zpow_two, ← zpow_two c, mul_inv_eq_iff_eq_mul, zpow_two]
    exact (zpow_two c ▸ hc.eq).symm
  obtain ⟨-, a, ha⟩ := eq_and_mem_of_conj_basePeriph hL two_ne_zero e
  exact (eq_and_mem_of_conj_basePeriph hL two_ne_zero ha.symm).2

omit hL in
/-- **The base is a free group.** -/
theorem isFreeGroup_base (hn : 0 < n) : IsFreeGroup (HorizontalBase ε g n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨ρ, hsurj, hker, -⟩ := exists_toFreeProduct ε g m (Fin.elim0 : Fin 0 → ℕ)
    (Fin.elim0 : Fin 0 → ℤ)
  have hρ : ρ fibre = 1 := MonoidHom.mem_ker.1 (hker ▸ Subgroup.mem_zpowers _)
  have hbij : Function.Bijective (ρ.comp baseSection) := by
    refine ⟨(injective_iff_map_eq_one _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1
        (hker ▸ MonoidHom.mem_ker.2 hx : baseSection x ∈ Subgroup.zpowers fibre)
      rw [← baseQuot_section x, ← hq, map_zpow, baseQuot_fibre, one_zpow]
    · obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨baseQuot x, eq_of_fibre_eq_one ρ hρ x⟩
  have : ∀ x, IsFreeGroup
      (Multiplicative (ZMod (factorOrder ε g m (Fin.elim0 : Fin 0 → ℕ) x))) := by
    rintro (i | x)
    · exact i.elim0
    · exact IsFreeGroup.ofMulEquiv (FreeGroup.mulEquivIntOfUnique (α := Unit))
  exact IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective _ hbij).symm

omit hL in
/-- No subgroup of the base is the group of a closed surface of genus two or more. -/
theorem isEmpty_subgroup_base_equiv_surface (hn : 0 < n) (K : Subgroup (HorizontalBase ε g n))
    {l : ℕ} (hl : 2 ≤ l) :
    IsEmpty (K ≃* PresentedGroup {Port.SurfaceWord.orientableWord l}) := ⟨fun e => by
  have := isFreeGroup_base (ε := ε) (g := g) hn
  have := Port.SurfaceWord.eq_zero_of_mulEquiv_orientableWord e
  omega⟩

omit hL in
/-- An isomorphism of bases that keeps the characters lifts to the bordered groups. -/
theorem exists_baseLiftHom (ψ : HorizontalBase ε g n →* HorizontalBase ε' g' n')
    (hψ : ∀ x, baseChar (ψ x) = baseChar x) :
    ∃ φ : BaseLift ε g n →* BaseLift ε' g' n',
      φ fibre = fibre ∧ ∀ x, φ (baseSection x) = baseSection (ψ x) := by
  let f : Option (Gen ε g (0 + n)) → BaseLift ε' g' n' :=
    fun a => a.elim fibre fun a => baseSection (ψ (PresentedGroup.of a))
  have hlift : ∀ W, FreeGroup.lift f (liftWord W) = baseSection (ψ (PresentedGroup.mk _ W)) :=
    fun W => DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift f).comp liftWord)
      ((baseSection.comp ψ).comp (PresentedGroup.mk _)) fun a => by
        simp [liftWord, f, PresentedGroup.of]) W
  have hh : FreeGroup.lift f fibreGen = fibre := by simp [fibreGen, f]
  have hrels : ∀ W ∈ borderedRels ε g n (Fin.elim0 : Fin 0 → ℕ) (Fin.elim0 : Fin 0 → ℤ),
      FreeGroup.lift f W = 1 := by
    rintro W (⟨a, rfl⟩ | rfl | ⟨i, -⟩)
    · have h := conj_fibre_bordered (baseSection (ψ (PresentedGroup.of a)))
      rw [sign_baseSection, hψ, show baseChar (PresentedGroup.of a : HorizontalBase ε g n) =
        baseSign a from PresentedGroup.toGroup.of _] at h
      rw [map_mul, map_mul, map_mul, map_inv, map_zpow, hh, FreeGroup.lift_apply_of,
        show f (some a) = baseSection (ψ (PresentedGroup.of a)) from rfl, h, zpow_neg,
        mul_inv_cancel]
    · rw [hlift]
      exact (congrArg _ (congrArg ψ (PresentedGroup.one_of_mem (Set.mem_insert _ _)))).trans
        (by rw [map_one, map_one])
    · exact i.elim0
  refine ⟨PresentedGroup.toGroup hrels, PresentedGroup.toGroup.of _, fun x => ?_⟩
  refine DFunLike.congr_fun (PresentedGroup.ext
    (φ := (PresentedGroup.toGroup hrels).comp baseSection) (ψ := baseSection.comp ψ) fun a => ?_) x
  rw [MonoidHom.comp_apply, baseSection, PresentedGroup.toGroup.of, PresentedGroup.toGroup.of]
  rfl

omit hL in
/-- **An isomorphism of bases that keeps the characters and the circles keeps the invariants.** -/
theorem exists_invariants_baseEquiv (hn : 0 < n) (hε : ε = false → 0 < g)
    (hε' : ε' = false → 0 < g') (ψ : HorizontalBase ε g n ≃* HorizontalBase ε' g' n')
    (hψ : ∀ x, baseChar (ψ x) = baseChar x) (σ : Fin n ≃ Fin n') (a : Fin n → ℤˣ)
    (y : Fin n → HorizontalBase ε' g' n')
    (hy : ∀ j, ψ (basePeriph j) = y j * basePeriph (σ j) ^ (a j : ℤ) * (y j)⁻¹) :
    ε = ε' ∧ g = g' ∧ ∃ d : ℤˣ, ∀ j, a j * baseChar (y j) = d := by
  obtain ⟨F, hF, hFs⟩ := exists_baseLiftHom ψ.toMonoidHom hψ
  obtain ⟨F', hF', hFs'⟩ := exists_baseLiftHom ψ.symm.toMonoidHom fun x => by
    rw [MulEquiv.coe_toMonoidHom, ← hψ, ψ.apply_symm_apply]
  have hcomp : ∀ {δ δ' : Bool} {k k' m m' : ℕ} (A : BaseLift δ k m →* BaseLift δ' k' m')
      (B : BaseLift δ' k' m' →* BaseLift δ k m) (Φ : HorizontalBase δ k m → HorizontalBase δ' k' m')
      (Ψ : HorizontalBase δ' k' m' → HorizontalBase δ k m), A fibre = fibre → B fibre = fibre →
      (∀ x, A (baseSection x) = baseSection (Φ x)) → (∀ x, B (baseSection x) = baseSection (Ψ x)) →
      (∀ x, Ψ (Φ x) = x) → B.comp A = MonoidHom.id _ := by
    intro δ δ' k k' m m' A B Φ Ψ hA hB hAs hBs hΦ
    refine PresentedGroup.ext fun a => ?_
    cases a with
    | none =>
      show B (A fibre) = fibre
      rw [hA, hB]
    | some a =>
      have e : (PresentedGroup.of (some a) : BaseLift δ k m) =
          baseSection (PresentedGroup.of a) := by rw [baseSection, PresentedGroup.toGroup.of]
      rw [e, MonoidHom.comp_apply, MonoidHom.id_apply, hAs, hBs, hΦ]
  let φ := F.toMulEquiv F' (hcomp F F' ψ ψ.symm hF hF' hFs hFs' ψ.symm_apply_apply)
    (hcomp F' F ψ.symm ψ hF' hF hFs' hFs ψ.apply_symm_apply)
  have hmark : IsMarked φ σ a 0 (fun j => baseSection (y j)) 1 := by
    refine ⟨by rw [Units.val_one, zpow_one]; exact hF, fun j => ?_⟩
    show F (periph j) = _
    rw [← baseSection_periph, hFs, MulEquiv.coe_toMonoidHom, hy]
    simp [baseSection_periph]
  obtain ⟨h1, h2, d, hd, -, -⟩ :=
    hmark.exists_invariants_of_bordered hn (fun i => i.elim0) (fun i => i.elim0) hε hε'
  exact ⟨h1, h2, d, fun j => by rw [← sign_baseSection]; exact hd j⟩

omit hL in
/-- An isomorphism that fixes the fibre keeps the character. -/
theorem sign_map_of_map_fibre (hn : 0 < n') (φ : BaseLift ε g n →* BaseLift ε' g' n')
    (hφ : φ fibre = fibre) (x : BaseLift ε g n) : sign (φ x) = sign x := by
  have h := conj_fibre_bordered (φ x)
  rw [← hφ, ← map_inv, ← map_mul, ← map_mul, conj_fibre_bordered, map_zpow, hφ] at h
  refine Units.ext (sub_eq_zero.1 (fibre_zpow_eq_one (ε := ε') (g := g')
    (α := (Fin.elim0 : Fin 0 → ℕ)) (β := (Fin.elim0 : Fin 0 → ℤ)) (fun i => i.elim0) hn ?_))
  rw [zpow_sub, ← h, mul_inv_cancel]

omit hL in
/-- **Every datum has an isomorphism of the base.** -/
theorem exists_baseEquiv (hn : 0 < n) (hε : ε = false → 0 < g) (σ : Equiv.Perm (Fin n))
    (u : Fin n → ℤˣ) (hu : ε = true → ∀ j, u j = 1) (d : ℤˣ) :
    ∃ (ψ : HorizontalBase ε g n ≃* HorizontalBase ε g n) (y : Fin n → HorizontalBase ε g n),
      (∀ x, baseChar (ψ x) = baseChar x) ∧ ∀ j, baseChar (y j) = u j ∧
        ψ (basePeriph j) = y j * basePeriph (σ j) ^ ((d * u j : ℤˣ) : ℤ) * (y j)⁻¹ := by
  obtain ⟨φ, y, hφ, hy⟩ := exists_isMarked_of_invariants (α := (Fin.elim0 : Fin 0 → ℕ))
    (β := (Fin.elim0 : Fin 0 → ℤ)) (A := (Fin.elim0 : Fin 0 → ℕ))
    (B := (Fin.elim0 : Fin 0 → ℤ)) hε (fun i => i.elim0) σ (Equiv.refl _) 1 d u hu 0
    (fun i => i.elim0) (fun i => i.elim0) (by simp)
  have h1 : φ fibre = fibre := by simpa using hφ.map_fibre
  have h1' : φ.symm fibre = fibre := φ.symm_apply_eq.2 h1.symm
  have hφsec : ∀ x, baseQuot (φ x) = baseQuot (φ (baseSection (baseQuot x))) := fun x =>
    (eq_of_fibre_eq_one (baseQuot.comp φ.toMonoidHom) (by simp [h1, baseQuot_fibre]) x).symm
  have hφsec' : ∀ x, baseQuot (φ.symm x) = baseQuot (φ.symm (baseSection (baseQuot x))) :=
    fun x => (eq_of_fibre_eq_one (baseQuot.comp φ.symm.toMonoidHom)
      (by simp [h1', baseQuot_fibre]) x).symm
  let ψ : HorizontalBase ε g n ≃* HorizontalBase ε g n :=
    (baseQuot.comp (φ.toMonoidHom.comp baseSection)).toMulEquiv
      (baseQuot.comp (φ.symm.toMonoidHom.comp baseSection))
      (MonoidHom.ext fun x => by
        show baseQuot (φ.symm (baseSection (baseQuot (φ (baseSection x))))) = x
        rw [← hφsec', φ.symm_apply_apply, baseQuot_section])
      (MonoidHom.ext fun x => by
        show baseQuot (φ (baseSection (baseQuot (φ.symm (baseSection x))))) = x
        rw [← hφsec, φ.apply_symm_apply, baseQuot_section])
  have hq : ∀ z : BaseLift ε g n, baseChar (baseQuot z) = sign z := fun z => by
    rw [← sign_baseSection, eq_of_fibre_eq_one sign sign_fibre]
  refine ⟨ψ, fun j => baseQuot (y j), fun x => ?_, fun j => ⟨by rw [hq, hy], ?_⟩⟩
  · show baseChar (baseQuot (φ (baseSection x))) = _
    rw [hq]
    exact (sign_map_of_map_fibre hn φ.toMonoidHom h1 _).trans (sign_baseSection x)
  · show baseQuot (φ (baseSection (basePeriph j))) = _
    rw [baseSection_periph, hφ.map_periph]
    simp [baseQuot_periph]

end LowDimensionalTopology.Fibred
