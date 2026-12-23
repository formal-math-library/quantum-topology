import Canon.Lemmas.LanglandsTheory.RelativeDet.PushedLine
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Ranked

/-!
# Relative determinants under projections of lattices

If two lattices are the sums of two others and of one common module, and agreeing pairs agree on
the common parts, the relative determinants are those of the others: the stages with the whole
common part are enough.  This is compatible with pushing, with extending and with composing.

## Main definitions

* `MainEquivalence.LatticeProjection`: projections of lattices for which agreeing pairs lift.
* `MainEquivalence.LatticeProjection.family`: the values of a family at the stages over those of the
  images.

## Main results

* `MainEquivalence.LatticeProjection.exists_relativeDetLine_equiv`: the relative determinants are
  the same.
* `MainEquivalence.LatticeProjection.isPushedBy_family_iff`,
  `MainEquivalence.LatticeProjection.exists_composite`
-/

noncomputable section

universe u

open exteriorPower LanglandsTheory LanglandsSpectral LanglandsStatement
  LanglandsStatement.RankedDet
open scoped ExteriorAlgebra

namespace MainEquivalence

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ M₀ M₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁]
  [AddCommGroup M₀] [Module A M₀] [Module R M₀] [IsScalarTower R A M₀]
  [AddCommGroup M₁] [Module A M₁] [Module R M₁] [IsScalarTower R A M₁]

/-- Maps of exterior powers along the two ways around a square agree. -/
theorem map_map_eq {M P Q T : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T] {n : ℕ} {a : P →ₗ[R] T}
    {b : M →ₗ[R] P} {c : Q →ₗ[R] T} {d : M →ₗ[R] Q} (h : a ∘ₗ b = c ∘ₗ d) (x : ⋀[R]^n M) :
    exteriorPower.map n a (exteriorPower.map n b x) =
      exteriorPower.map n c (exteriorPower.map n d x) := by
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, h, exteriorPower.map_comp,
    LinearMap.comp_apply]

/-- Maps of exterior powers of a map and a retraction of it compose to the identity. -/
theorem map_map_self {M P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    {n : ℕ} {a : P →ₗ[R] M} {b : M →ₗ[R] P} (h : a ∘ₗ b = LinearMap.id) (x : ⋀[R]^n M) :
    exteriorPower.map n a (exteriorPower.map n b x) = x := by
  rw [← LinearMap.comp_apply, ← exteriorPower.map_comp, h, exteriorPower.map_id, LinearMap.id_apply]

theorem relates_congr {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {ω : Family R J Γ}
    {K K' : Submodule A (N₀ × N₁)} (e : K = K') {n : ℕ} (h : IsStage R J Γ K n)
    (h' : IsStage R J Γ K' n) {x x' : ⋀[R]^n N₀} (hx : x = x') {y y' : ⋀[R]^n N₁} (hy : y = y') :
    Relates ω ⟨(K, n), h⟩ x y ↔ Relates ω ⟨(K', n), h'⟩ x' y' := by
  subst e hx hy
  rfl

/-- Projections of two lattices onto two others, with the same kernel: an agreeing pair of the
images lifts to an agreeing pair with any given lift of one of its members. -/
structure LatticeProjection (Δ : Submodule A (M₀ × M₁)) (Γ : Submodule A (N₀ × N₁)) where
  /-- The projection of the first lattice. -/
  fst : M₀ →ₗ[A] N₀
  /-- The projection of the second lattice. -/
  snd : M₁ →ₗ[A] N₁
  surjective_fst : Function.Surjective fst
  surjective_snd : Function.Surjective snd
  mem : ∀ p ∈ Δ, (fst p.1, snd p.2) ∈ Γ
  exists_snd : ∀ v b, (fst v, b) ∈ Γ → ∃ v', snd v' = b ∧ (v, v') ∈ Δ
  exists_fst : ∀ v' a, (a, snd v') ∈ Γ → ∃ v, fst v = a ∧ (v, v') ∈ Δ

namespace LatticeProjection

variable {J : Ideal A} {Δ : Submodule A (M₀ × M₁)} {Γ : Submodule A (N₀ × N₁)}
  (e : LatticeProjection Δ Γ)

/-- The agreeing pairs over some pairs. -/
def over (K : Submodule A (N₀ × N₁)) : Submodule A (M₀ × M₁) :=
  Δ ⊓ K.comap (e.fst.prodMap e.snd)

theorem mem_over {K : Submodule A (N₀ × N₁)} {p : M₀ × M₁} :
    p ∈ e.over K ↔ p ∈ Δ ∧ (e.fst p.1, e.snd p.2) ∈ K :=
  Iff.rfl

theorem map_fst_over {K : Submodule A (N₀ × N₁)} (h : K ≤ Γ) :
    (e.over K).map (LinearMap.fst A M₀ M₁) = (K.map (LinearMap.fst A N₀ N₁)).comap e.fst := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, hp.2, rfl⟩
  · rintro ⟨p, hp, hpv⟩
    obtain ⟨v', hv', hm⟩ := e.exists_snd v p.2 (hpv ▸ h hp)
    exact ⟨(v, v'), ⟨hm, show (e.fst v, e.snd v') ∈ K from hv' ▸ hpv ▸ hp⟩, rfl⟩

theorem map_snd_over {K : Submodule A (N₀ × N₁)} (h : K ≤ Γ) :
    (e.over K).map (LinearMap.snd A M₀ M₁) = (K.map (LinearMap.snd A N₀ N₁)).comap e.snd := by
  ext v
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, hp.2, rfl⟩
  · rintro ⟨p, hp, hpv⟩
    obtain ⟨v', hv', hm⟩ := e.exists_fst v p.1 (hpv ▸ h hp)
    exact ⟨(v', v), ⟨hm, show (e.fst v', e.snd v) ∈ K from hv' ▸ hpv ▸ hp⟩, rfl⟩

/-- A quotient of a module as that of the inverse image under a surjective map. -/
def quotientComap {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    {f : M →ₗ[A] N} (hf : Function.Surjective f) {L' : Submodule A M} {L : Submodule A N}
    (h : L' = L.comap f) : (M ⧸ L') ≃ₗ[A] N ⧸ L :=
  (Submodule.quotEquivOfEq L' (LinearMap.ker (L.mkQ ∘ₗ f))
    (by rw [h, LinearMap.ker_comp, Submodule.ker_mkQ])).trans
      ((L.mkQ ∘ₗ f).quotKerEquivOfSurjective (L.mkQ_surjective.comp hf))

/-- The isomorphism of the first quotients at corresponding sets of pairs. -/
def quotientFst {K : Submodule A (N₀ × N₁)} (h : K ≤ Γ) :
    (M₀ ⧸ (e.over K).map (LinearMap.fst A M₀ M₁)) ≃ₗ[R] N₀ ⧸ K.map (LinearMap.fst A N₀ N₁) :=
  (quotientComap e.surjective_fst (e.map_fst_over h)).restrictScalars R

/-- The isomorphism of the second quotients at corresponding sets of pairs. -/
def quotientSnd {K : Submodule A (N₀ × N₁)} (h : K ≤ Γ) :
    (M₁ ⧸ (e.over K).map (LinearMap.snd A M₀ M₁)) ≃ₗ[R] N₁ ⧸ K.map (LinearMap.snd A N₀ N₁) :=
  (quotientComap e.surjective_snd (e.map_snd_over h)).restrictScalars R

/-- Stages correspond to stages. -/
theorem isStage_over {K : Submodule A (N₀ × N₁)} {n : ℕ} (h : IsStage R J Γ K n) :
    IsStage R J Δ (e.over K) n := by
  obtain ⟨hK, ⟨hf, hp, hr⟩, ⟨hf', hp', hr'⟩, m, hm, hm'⟩ := h
  refine ⟨inf_le_left,
    ⟨Module.Finite.equiv (e.quotientFst hK).symm,
      Module.Projective.of_equiv (e.quotientFst hK).symm, fun p => ?_⟩,
    ⟨Module.Finite.equiv (e.quotientSnd hK).symm,
      Module.Projective.of_equiv (e.quotientSnd hK).symm, fun p => ?_⟩, m, ?_, ?_⟩
  · rw [Module.rankAtStalk_eq_of_equiv (e.quotientFst hK)]
    exact hr p
  · rw [Module.rankAtStalk_eq_of_equiv (e.quotientSnd hK)]
    exact hr' p
  · rw [e.map_fst_over hK, ← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact (Submodule.smul_mono le_rfl le_top).trans hm
  · rw [e.map_snd_over hK, ← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact (Submodule.smul_mono le_rfl le_top).trans hm'

/-- The stage over a stage. -/
abbrev stage (s : Stage R J Γ) : Stage R J Δ :=
  ⟨(e.over s.1.1, s.1.2), e.isStage_over s.2⟩

/-- The values of a family at the stages over those of the images. -/
def family (ω : Family R J Δ) : Family R J Γ := fun s =>
  exteriorPower.map s.1.2 (e.quotientSnd (R := R) s.2.1).toLinearMap ∘ₗ
    ω (e.stage s) ∘ₗ exteriorPower.map s.1.2 (e.quotientFst (R := R) s.2.1).symm.toLinearMap

/-- It relates the images of what the family relates. -/
theorem relates_family {ω : Family R J Δ} {s : Stage R J Γ} {x : ⋀[R]^s.1.2 M₀}
    {y : ⋀[R]^s.1.2 M₁} : Relates (e.family ω) s
      (exteriorPower.map _ (e.fst.restrictScalars R) x)
      (exteriorPower.map _ (e.snd.restrictScalars R) y) ↔ Relates ω (e.stage s) x y := by
  have h₀ : exteriorPower.map s.1.2 (e.quotientFst (R := R) s.2.1).symm.toLinearMap
        (exteriorPower.map s.1.2 ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R)
          (exteriorPower.map _ (e.fst.restrictScalars R) x)) =
      exteriorPower.map s.1.2 (((e.over s.1.1).map (LinearMap.fst A M₀ M₁)).mkQ.restrictScalars R)
        x := by
    refine (congrArg _ (map_map_eq (c := (e.quotientFst (R := R) s.2.1).toLinearMap)
      (d := ((e.over s.1.1).map (LinearMap.fst A M₀ M₁)).mkQ.restrictScalars R)
      (by exact LinearMap.ext fun _ => rfl) x)).trans ?_
    exact map_map_self (by simp) _
  have h₁ : exteriorPower.map s.1.2 ((s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
        (exteriorPower.map _ (e.snd.restrictScalars R) y) =
      exteriorPower.map s.1.2 (e.quotientSnd (R := R) s.2.1).toLinearMap
        (exteriorPower.map s.1.2
          (((e.over s.1.1).map (LinearMap.snd A M₀ M₁)).mkQ.restrictScalars R) y) :=
    map_map_eq (by exact LinearMap.ext fun _ => rfl) y
  have hinj : Function.Injective
      (exteriorPower.map s.1.2 (e.quotientSnd (R := R) s.2.1).toLinearMap) :=
    Function.LeftInverse.injective
      (g := exteriorPower.map s.1.2 (e.quotientSnd (R := R) s.2.1).symm.toLinearMap) fun z =>
        map_map_self (by simp) z
  change exteriorPower.map s.1.2 (e.quotientSnd (R := R) s.2.1).toLinearMap (ω (e.stage s) _) = _ ↔
    ω (e.stage s) _ = _
  rw [h₁, hinj.eq_iff, h₀]

/-- An agreeing pair of the images in a set of pairs lifts. -/
theorem exists_mem_over {K : Submodule A (N₀ × N₁)} (hK : K ≤ Γ) {q : N₀ × N₁} (hq : q ∈ K) :
    ∃ p ∈ e.over K, (e.fst p.1, e.snd p.2) = q := by
  obtain ⟨v, hv⟩ := e.surjective_fst q.1
  obtain ⟨v', hv', hm⟩ := e.exists_snd v q.2 (hv ▸ hK hq)
  have h : (e.fst v, e.snd v') = q := Prod.ext hv hv'
  exact ⟨(v, v'), ⟨hm, show (e.fst v, e.snd v') ∈ K from h.symm ▸ hq⟩, h⟩

/-- Compatible families go to compatible ones. -/
theorem isCompatible_family {ω : Family R J Δ} (hω : IsCompatible ω) :
    IsCompatible (e.family ω) := fun s m K h hK w hw x => by
  obtain ⟨x, rfl⟩ := exteriorPower.map_surjective (n := s.1.2)
    (f := e.fst.restrictScalars R) e.surjective_fst x
  choose p hp hpw using fun i => e.exists_mem_over s.2.1 (hw i)
  obtain ⟨y, hy, hy'⟩ := hω (e.stage s) m (e.over K) (e.isStage_over h)
    (fun q hq => ⟨hq.1, hK hq.2⟩) p hp x
  refine ⟨exteriorPower.map _ (e.snd.restrictScalars R) y, e.relates_family.2 hy, ?_⟩
  have key := (e.relates_family (s := ⟨(K, s.1.2 + m), h⟩)).2 hy'
  rw [map_wedgeRight, map_wedgeRight] at key
  obtain rfl : (fun i => (e.fst (p i).1, e.snd (p i).2)) = w := funext hpw
  exact key

variable (R J) in
/-- The map of the relative determinants. -/
def line : rankedDetLine R J Δ →ₗ[R] rankedDetLine R J Γ where
  toFun ω := ⟨e.family ω.1, e.isCompatible_family ω.2⟩
  map_add' ω ω' := Subtype.ext (funext fun s => by
    simp [family, LinearMap.add_comp, LinearMap.comp_add])
  map_smul' r ω := Subtype.ext (funext fun s => by
    simp [family, LinearMap.smul_comp, LinearMap.comp_smul])

section Equiv

variable (hΔ₀ : ∀ p ∈ Δ, p.1 = 0 → p = 0) (hΔ₁ : ∀ p ∈ Δ, p.2 = 0 → p = 0)
  (hΔ : ∀ s t : Stage R J Δ, ∃ u : Stage R J Δ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)
  (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
  (hΓ : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)
  (s : Stage R J Γ)

include hΔ₀ hΔ₁ hΔ hΓ₀ hΓ₁ hΓ s

/-- The compatible families are the same, if the lattices have stages. -/
theorem bijective_line : Function.Bijective (e.line R J) := by
  refine ((bijective_atStage hΓ₀ hΓ₁ hΓ s).of_comp_iff' _).1 ?_
  have h := bijective_atStage hΔ₀ hΔ₁ hΔ (e.stage s)
  refine Function.Bijective.comp (g := fun ω => exteriorPower.map s.1.2
    (e.quotientSnd (R := R) s.2.1).toLinearMap ∘ₗ ω ∘ₗ exteriorPower.map s.1.2
      (e.quotientFst (R := R) s.2.1).symm.toLinearMap) ?_ h
  refine Function.bijective_iff_has_inverse.2 ⟨fun ω => exteriorPower.map s.1.2
    (e.quotientSnd (R := R) s.2.1).symm.toLinearMap ∘ₗ ω ∘ₗ exteriorPower.map s.1.2
      (e.quotientFst (R := R) s.2.1).toLinearMap, fun ω => LinearMap.ext fun x => ?_,
    fun ω => LinearMap.ext fun x => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [map_map_self (by simp), map_map_self (by simp)]
  · simp only [LinearMap.comp_apply]
    rw [map_map_self (by simp), map_map_self (by simp)]

/-- **The relative determinants are the same**, if all common lattices hold stages. -/
theorem exists_relativeDetLine_equiv {I : Ideal A} (hI : ∃ a, I ^ a ≤ J)
    (hΔc : ∀ L : RelativeDet.CommonLattice R I Δ, ∃ s : Stage R J Δ, s.1.1 ≤ L.pairs)
    (hΓc : ∀ L : RelativeDet.CommonLattice R I Γ, ∃ s : Stage R J Γ, s.1.1 ≤ L.pairs) :
    ∃ E : relativeDetLine R I Γ ≃ₗ[R] relativeDetLine R I Δ, ∀ ω,
      e.family (RelativeDet.ranked hI (E ω).1) = RelativeDet.ranked hI ω.1 := by
  let a := LinearEquiv.ofBijective _ (RelativeDet.bijective_toRanked hI hΓ₀ hΓ₁ hΓ hΓc ⟨s⟩)
  let b := LinearEquiv.ofBijective _
    (RelativeDet.bijective_toRanked hI hΔ₀ hΔ₁ hΔ hΔc ⟨e.stage s⟩)
  let l := LinearEquiv.ofBijective _ (e.bijective_line hΔ₀ hΔ₁ hΔ hΓ₀ hΓ₁ hΓ s)
  refine ⟨a.trans (l.symm.trans b.symm), fun ω => congrArg Subtype.val (?_ : l (b _) = a ω)⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

end Equiv

section Push

variable {R' A' : Type u} [CommRing R'] [CommRing A'] [Algebra R R'] [Algebra R' A']
  {N₀' N₁' M₀' M₁' : Type u}
  [AddCommGroup N₀'] [Module A' N₀'] [Module R' N₀'] [IsScalarTower R' A' N₀']
  [AddCommGroup N₁'] [Module A' N₁'] [Module R' N₁'] [IsScalarTower R' A' N₁']
  [AddCommGroup M₀'] [Module A' M₀'] [Module R' M₀'] [IsScalarTower R' A' M₀']
  [AddCommGroup M₁'] [Module A' M₁'] [Module R' M₁'] [IsScalarTower R' A' M₁']
  {J' : Ideal A'} {Δ' : Submodule A' (M₀' × M₁')} {Γ' : Submodule A' (N₀' × N₁')}
  (e' : LatticeProjection Δ' Γ') {φ : A →+* A'} {g₀ : M₀ →ₛₗ[algebraMap R R'] M₀'}
  {g₁ : M₁ →ₛₗ[algebraMap R R'] M₁'} {f₀ : N₀ →ₛₗ[algebraMap R R'] N₀'}
  {f₁ : N₁ →ₛₗ[algebraMap R R'] N₁'}

/-- A family relates the images of changed elements if it relates the changed elements. -/
theorem relates_family_semilinearMap (h₀ : ∀ v, f₀ (e.fst v) = e'.fst (g₀ v))
    (h₁ : ∀ v, f₁ (e.snd v) = e'.snd (g₁ v)) {ω' : Family R' J' Δ'} (s : Stage R' J' Γ')
    (x : ⋀[R]^s.1.2 M₀) (y : ⋀[R]^s.1.2 M₁) :
    Relates (e'.family ω') s
        (semilinearMap (algebraMap R R') _ f₀ (exteriorPower.map _ (e.fst.restrictScalars R) x))
        (semilinearMap (algebraMap R R') _ f₁ (exteriorPower.map _ (e.snd.restrictScalars R) y)) ↔
      Relates ω' (e'.stage s) (semilinearMap (algebraMap R R') _ g₀ x)
        (semilinearMap (algebraMap R R') _ g₁ y) := by
  have a₀ := map_semilinearMap_comm (e.fst.restrictScalars R) (e'.fst.restrictScalars R') g₀ f₀ h₀ x
  have a₁ := map_semilinearMap_comm (e.snd.restrictScalars R) (e'.snd.restrictScalars R') g₁ f₁ h₁ y
  rw [← a₀, ← a₁]
  exact e'.relates_family

/-- The stage over that of the image is that of the image of the stage over it. -/
theorem imageStage_over (hΔ : IsParamChange φ g₀ g₁ J J' Δ Δ')
    (hΓ : IsParamChange φ f₀ f₁ J J' Γ Γ') (h₀ : ∀ v, f₀ (e.fst v) = e'.fst (g₀ v))
    (h₁ : ∀ v, f₁ (e.snd v) = e'.snd (g₁ v)) [Nontrivial R'] (s : Stage R J Γ) :
    imageStage g₀ g₁ (e.over s.1.1) = e'.over (imageStage f₀ f₁ s.1.1) := by
  refine eq_of_le_of_isStage hΔ.injective₀' (e'.isStage_over (hΓ.isStage_imageStage s))
    (hΔ.isStage_imageStage (e.stage s)) (Submodule.span_le.2 ?_)
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨hΔ.mem p hp.1, Submodule.subset_span ⟨_, hp.2, ?_⟩⟩
  exact Prod.ext (h₀ _) (h₁ _)

/-- **Pushes of compatible families are those of their images.** -/
theorem isPushedBy_family_iff (hΔ : IsParamChange φ g₀ g₁ J J' Δ Δ')
    (hΓ : IsParamChange φ f₀ f₁ J J' Γ Γ') (h₀ : ∀ v, f₀ (e.fst v) = e'.fst (g₀ v))
    (h₁ : ∀ v, f₁ (e.snd v) = e'.snd (g₁ v)) (s : Stage R J Γ) {ω : Family R J Δ}
    (hω : IsCompatible ω) {ω' : Family R' J' Δ'} (hω' : IsCompatible ω') :
    IsPushedBy f₀ f₁ (e.family ω) (e'.family ω') ↔ IsPushedBy g₀ g₁ ω ω' := by
  refine (hΓ.isPushedBy_iff_pushedAt (ω := ⟨e.family ω, e.isCompatible_family hω⟩)
    (z := ⟨e'.family ω', e'.isCompatible_family hω'⟩) s).trans (Iff.trans ?_
      (hΔ.isPushedBy_iff_pushedAt (ω := ⟨ω, hω⟩) (z := ⟨ω', hω'⟩) (e.stage s)).symm)
  refine (subsingleton_or_nontrivial R').elim (fun _ => iff_of_true
    (fun x y _ => (Module.subsingleton R' _).elim _ _)
      fun x y _ => (Module.subsingleton R' _).elim _ _) fun _ => ?_
  have hi := imageStage_over e e' hΔ hΓ h₀ h₁ s
  have key (x : ⋀[R]^s.1.2 M₀) (y : ⋀[R]^s.1.2 M₁) :=
    (relates_family_semilinearMap e e' h₀ h₁ (ω' := ω')
      ⟨(imageStage f₀ f₁ s.1.1, s.1.2), hΓ.isStage_imageStage s⟩ x y).trans
      (relates_congr hi.symm _ (hΔ.isStage_imageStage (e.stage s)) rfl rfl)
  refine ⟨fun h x y hxy => (key x y).1 (h _ _ (e.relates_family.2 hxy)), fun h => ?_⟩
  refine (exteriorPower.map_surjective (n := s.1.2) (f := e.fst.restrictScalars R)
    e.surjective_fst).forall.2 fun x => ?_
  refine (exteriorPower.map_surjective (n := s.1.2) (f := e.snd.restrictScalars R)
    e.surjective_snd).forall.2 fun y => ?_
  exact fun hxy => (key x y).2 (h x y (e.relates_family.1 hxy))

end Push

section Extension

variable {B : Type u} [CommRing B] [Algebra R B] {P₀ P₁ Q₀ Q₁ : Type u}
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁]
  [AddCommGroup Q₀] [Module B Q₀] [Module R Q₀] [IsScalarTower R B Q₀]
  [AddCommGroup Q₁] [Module B Q₁] [Module R Q₁] [IsScalarTower R B Q₁]
  {JB : Ideal B} {ΓB : Submodule B (P₀ × P₁)} {ΔB : Submodule B (Q₀ × Q₁)}
  (g : LatticeProjection ΔB ΓB)

/-- **The image of an extension extends the image.** -/
theorem isExtensionOf_family {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁} {ρ₀ : Q₀ →ₗ[R] M₀}
    {ρ₁ : Q₁ →ₗ[R] M₁} (h₀ : ∀ v, e.fst (ρ₀ v) = π₀ (g.fst v))
    (h₁ : ∀ v, e.snd (ρ₁ v) = π₁ (g.snd v)) (hρ : ∀ p ∈ ΔB, (ρ₀ p.1, ρ₁ p.2) ∈ Δ)
    {ω : Family R JB ΔB} {ω' : Family R J Δ} (h : IsExtensionOf ρ₀ ρ₁ ω ω') :
    IsExtensionOf π₀ π₁ (g.family ω) (e.family ω') := by
  intro s m K hK hres w hw
  refine (exteriorPower.map_surjective (n := s.1.2) (f := g.fst.restrictScalars R)
    g.surjective_fst).forall.2 fun x => ?_
  refine (exteriorPower.map_surjective (n := s.1.2) (f := g.snd.restrictScalars R)
    g.surjective_snd).forall.2 fun y => ?_
  have a₀ : exteriorPower.map s.1.2 π₀ (exteriorPower.map _ (g.fst.restrictScalars R) x) =
      exteriorPower.map s.1.2 (e.fst.restrictScalars R) (exteriorPower.map _ ρ₀ x) :=
    map_map_eq (by exact LinearMap.ext fun v => (h₀ v).symm) x
  have a₁ : exteriorPower.map s.1.2 π₁ (exteriorPower.map _ (g.snd.restrictScalars R) y) =
      exteriorPower.map s.1.2 (e.snd.restrictScalars R) (exteriorPower.map _ ρ₁ y) :=
    map_map_eq (by exact LinearMap.ext fun v => (h₁ v).symm) y
  rw [a₀, a₁]
  intro hxy
  choose p hp hpw using fun i => g.exists_mem_over le_rfl (hw i).1
  have hover (q : Q₀ × Q₁) (hq : q ∈ ΔB) (hs : (π₀ (g.fst q.1), π₁ (g.snd q.2)) ∈ s.1.1) :
      (ρ₀ q.1, ρ₁ q.2) ∈ e.over s.1.1 := by
    refine ⟨hρ q hq, ?_⟩
    change (e.fst (ρ₀ q.1), e.snd (ρ₁ q.2)) ∈ s.1.1
    rwa [h₀, h₁]
  have key := h (e.stage s) m (g.over K) (g.isStage_over hK)
    (fun q hq => hover q hq.1 (hres _ hq.2)) p
    (fun i => ⟨(hp i).1, hover _ (hp i).1 (by
      have := (hw i).2
      rw [← hpw i] at this
      exact this)⟩) x y (e.relates_family.1 hxy)
  have key := (g.relates_family (s := ⟨(K, s.1.2 + m), hK⟩)).2 key
  rw [map_wedgeRight, map_wedgeRight] at key
  obtain rfl : (fun i => (g.fst (p i).1, g.snd (p i).2)) = w := funext hpw
  exact key

end Extension

section Composite

variable {N₂ M₂ : Type u} [AddCommGroup N₂] [Module A N₂] [Module R N₂] [IsScalarTower R A N₂]
  [AddCommGroup M₂] [Module A M₂] [Module R M₂] [IsScalarTower R A M₂]
  {Γ' : Submodule A (N₁ × N₂)} {Δ' : Submodule A (M₁ × M₂)} {Γ'' : Submodule A (N₀ × N₂)}
  {Δ'' : Submodule A (M₀ × M₂)} {e} {e' : LatticeProjection Δ' Γ'} {e'' : LatticeProjection Δ'' Γ''}

/-- **The image of a composite is the composite of the images.** -/
theorem isComposite_family (h₀ : e.fst = e''.fst) (h₁ : e.snd = e'.fst) (h₂ : e'.snd = e''.snd)
    {ω : Family R J Δ} {ω' : Family R J Δ'} {ω'' : Family R J Δ''} (h : IsComposite ω ω' ω'') :
    IsComposite (e.family ω) (e'.family ω') (e''.family ω'') := by
  intro n K K' K'' hK hK' hK'' a b c
  refine (exteriorPower.map_surjective (n := n) (f := e.fst.restrictScalars R)
    e.surjective_fst).forall.2 fun x => ?_
  refine (exteriorPower.map_surjective (n := n) (f := e.snd.restrictScalars R)
    e.surjective_snd).forall.2 fun y => ?_
  refine (exteriorPower.map_surjective (n := n) (f := e'.snd.restrictScalars R)
    e'.surjective_snd).forall.2 fun z hxy hyz => ?_
  have hxy := (e.relates_family (s := ⟨(K, n), hK⟩)).1 hxy
  rw [h₁] at hyz
  have hyz := (e'.relates_family (s := ⟨(K', n), hK'⟩)).1 hyz
  rw [h₀, h₂]
  refine (e''.relates_family (s := ⟨(K'', n), hK''⟩)).2 (h n (e.over K) (e'.over K') (e''.over K'')
    (e.isStage_over hK) (e'.isStage_over hK') (e''.isStage_over hK'') ?_ ?_ ?_ _ _ _ hxy hyz)
  · rw [e.map_fst_over hK.1, e''.map_fst_over hK''.1, a, h₀]
  · rw [e.map_snd_over hK.1, e'.map_fst_over hK'.1, b, h₁]
  · rw [e'.map_snd_over hK'.1, e''.map_snd_over hK''.1, c, h₂]

end Composite

section Runs

variable {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
  {N₂ M₂ P₀ P₁ Q₀ Q₁ U₁ U₂ V₁ V₂ : Type u}
  [AddCommGroup N₂] [Module A N₂] [Module R N₂] [IsScalarTower R A N₂]
  [AddCommGroup M₂] [Module A M₂] [Module R M₂] [IsScalarTower R A M₂]
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀]
  [AddCommGroup P₁] [Module B P₁] [Module R P₁] [IsScalarTower R B P₁]
  [AddCommGroup Q₀] [Module B Q₀] [Module R Q₀] [IsScalarTower R B Q₀]
  [AddCommGroup Q₁] [Module B Q₁] [Module R Q₁] [IsScalarTower R B Q₁]
  [AddCommGroup U₁] [Module C U₁] [Module R U₁] [IsScalarTower R C U₁]
  [AddCommGroup U₂] [Module C U₂] [Module R U₂] [IsScalarTower R C U₂]
  [AddCommGroup V₁] [Module C V₁] [Module R V₁] [IsScalarTower R C V₁]
  [AddCommGroup V₂] [Module C V₂] [Module R V₂] [IsScalarTower R C V₂]
  {Γ' : Submodule A (N₁ × N₂)} {Δ' : Submodule A (M₁ × M₂)} (e' : LatticeProjection Δ' Γ')
  {Γ'' : Submodule A (N₀ × N₂)} {Δ'' : Submodule A (M₀ × M₂)} (e'' : LatticeProjection Δ'' Γ'')
  {JB : Ideal B} {ΓB : Submodule B (P₀ × P₁)} {ΔB : Submodule B (Q₀ × Q₁)}
  (g : LatticeProjection ΔB ΓB)
  {JC : Ideal C} {ΓC : Submodule C (U₁ × U₂)} {ΔC : Submodule C (V₁ × V₂)}
  (l : LatticeProjection ΔC ΓC)

/-- The images of families have a composite if the families have one. -/
theorem exists_composite {π₀ : N₀ →ₗ[R] P₀} {π₁ : N₁ →ₗ[R] P₁} {ρ₀ : M₀ →ₗ[R] Q₀}
    {ρ₁ : M₁ →ₗ[R] Q₁} {μ₁ : N₁ →ₗ[R] U₁} {μ₂ : N₂ →ₗ[R] U₂} {ν₁ : M₁ →ₗ[R] V₁}
    {ν₂ : M₂ →ₗ[R] V₂} (h₀ : ∀ v, g.fst (ρ₀ v) = π₀ (e.fst v))
    (h₁ : ∀ v, g.snd (ρ₁ v) = π₁ (e.snd v)) (h₁' : ∀ v, l.fst (ν₁ v) = μ₁ (e'.fst v))
    (h₂ : ∀ v, l.snd (ν₂ v) = μ₂ (e'.snd v)) (hρ : ∀ p ∈ Δ, (ρ₀ p.1, ρ₁ p.2) ∈ ΔB)
    (hν : ∀ p ∈ Δ', (ν₁ p.1, ν₂ p.2) ∈ ΔC) (r₀ : e.fst = e''.fst) (r₁ : e.snd = e'.fst)
    (r₂ : e'.snd = e''.snd) {ω₁ : Family R JB ΔB} {ω₂ : Family R JC ΔC} {ω₃ : Family R J Δ''}
    (h : ∃ (η₁ : rankedDetLine R J Δ) (η₂ : rankedDetLine R J Δ'), IsExtensionOf ρ₀ ρ₁ η₁.1 ω₁ ∧
      IsExtensionOf ν₁ ν₂ η₂.1 ω₂ ∧ IsComposite η₁.1 η₂.1 ω₃) :
    ∃ (η₁ : rankedDetLine R J Γ) (η₂ : rankedDetLine R J Γ'),
      IsExtensionOf π₀ π₁ η₁.1 (g.family ω₁) ∧ IsExtensionOf μ₁ μ₂ η₂.1 (l.family ω₂) ∧
        IsComposite η₁.1 η₂.1 (e''.family ω₃) := by
  obtain ⟨η₁, η₂, b₁, b₂, b₃⟩ := h
  exact ⟨e.line R J η₁, e'.line R J η₂, g.isExtensionOf_family e h₀ h₁ hρ b₁,
    l.isExtensionOf_family e' h₁' h₂ hν b₂, isComposite_family r₀ r₁ r₂ b₃⟩

end Runs

end LatticeProjection

end MainEquivalence

end
