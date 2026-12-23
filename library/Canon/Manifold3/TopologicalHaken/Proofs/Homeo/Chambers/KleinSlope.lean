/-
A normal cyclic subgroup of the boundary group of a small piece is a slope of a fibration.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceStar
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.OfAction
import Canon.Manifold3.TorusDecomposition.Proofs.Annulus.SlopeOfAnnulus
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus
import Canon.Other.Proofs.Lemmas.Combinatorics.IntegerLine

/-!
# Fibrations of a small piece

Let a piece be virtually boundary and its group not commutative.  A class of a plane group that
spans a normal subgroup has a power among the powers of the fibre of some fibration: the group
acts by translations and reflections on a line on which the class is trivial.

## Main results

* `LowDimensionalTopology.Chambers.exists_affine_action`
* `LowDimensionalTopology.Chambers.exists_seifertFibration_of_normal_plane`
-/

noncomputable section

open Set Function MulAction
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece manifoldBoundary curveClass)
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness

namespace LowDimensionalTopology.Chambers

/-- **The line of a normal cyclic subgroup.**  A group with a subgroup of index two, free abelian
of rank two, acts on the integers by translations and reflections so that a given class of the
subgroup with normal cyclic subgroup is trivial, no edge is inverted and some class of the
subgroup moves every point. -/
theorem exists_affine_action {G : Type*} [Group G] (A : Subgroup G)
    (e : A ≃* Multiplicative (ℤ × ℤ)) (hA : A.index = 2) {a : G} (ha : a ∈ A) (ha1 : a ≠ 1)
    (hn : ∀ g, g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹) :
    ∃ σ τ : G → ℤ, (∀ g h, σ (g * h) = σ g * σ h ∧ τ (g * h) = σ g * τ h + τ g) ∧
      (σ 1 = 1 ∧ τ 1 = 0) ∧ (∀ g, σ g = 1 ∨ σ g = -1 ∧ 2 ∣ τ g) ∧ τ a = 0 ∧
      ∃ b ∈ A, σ b = 1 ∧ τ b ≠ 0 := by
  classical
  have := Subgroup.normal_of_index_eq_two hA
  obtain ⟨c, hc⟩ : ∃ c, c ∉ A := not_forall.1 fun h =>
    absurd ((Subgroup.eq_top_iff' A).2 h ▸ hA) (by rw [Subgroup.index_top]; norm_num)
  have hsq : ∀ g h : G, g ∉ A → h ∉ A → g * h ∈ A := fun g h hg hh =>
    (Subgroup.mul_mem_iff_of_index_two hA).2 (iff_of_false hg hh)
  set p := (e ⟨a, ha⟩).toAdd with hp
  have hp0 : p ≠ 0 := fun h => ha1 (congrArg Subtype.val
    (show (⟨a, ha⟩ : A) = 1 from e.injective (by rw [map_one]; exact h)))
  let ψ : A → ℤ := fun x => p.1 * (e x).toAdd.2 - p.2 * (e x).toAdd.1
  have hψmul : ∀ x y, ψ (x * y) = ψ x + ψ y := fun x y => by
    simp only [ψ, map_mul, toAdd_mul, Prod.fst_add, Prod.snd_add]
    ring
  have hψa : ψ ⟨a, ha⟩ = 0 := by simp [ψ, hp]; ring
  -- conjugation by `c` changes `ψ` by a sign
  let L : A →* A := (MulAut.conjNormal c : MulAut A).toMonoidHom
  let f : A → ℤ := fun x => ψ (L x)
  let L' : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) :=
    e.toMonoidHom.comp (L.comp e.symm.toMonoidHom)
  set α := p.1 * (L' (.ofAdd (1, 0))).toAdd.2 - p.2 * (L' (.ofAdd (1, 0))).toAdd.1 with hα
  set β := p.1 * (L' (.ofAdd (0, 1))).toAdd.2 - p.2 * (L' (.ofAdd (0, 1))).toAdd.1 with hβ
  have hflin : ∀ x, f x = α * (e x).toAdd.1 + β * (e x).toAdd.2 := fun x => by
    have hx : e x = Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ^ (e x).toAdd.1 *
        Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ (e x).toAdd.2 :=
      Multiplicative.toAdd.injective (by simp)
    have hLx : e (L x) = L' (e x) := by simp [L']
    simp only [f, ψ, hLx]
    conv_lhs => rw [hx]
    simp only [map_mul, map_zpow, toAdd_mul, toAdd_zpow, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hα, hβ]
    ring
  have hfa : f ⟨a, ha⟩ = 0 := by
    have : L ⟨a, ha⟩ = ⟨a, ha⟩ ∨ L ⟨a, ha⟩ = ⟨a, ha⟩⁻¹ := by
      refine (hn c).imp (fun h => Subtype.ext ?_) fun h => Subtype.ext ?_ <;>
        simpa [L] using h
    rcases this with h | h <;> simp [f, h, ψ, hp] <;> ring
  have hcross : ∀ x y, ψ x * f y = ψ y * f x := fun x y => by
    have h0 : α * p.1 + β * p.2 = 0 := by rw [← hflin ⟨a, ha⟩]; exact hfa
    rw [hflin, hflin]
    simp only [ψ]
    linear_combination ((e x).toAdd.2 * (e y).toAdd.1 - (e x).toAdd.1 * (e y).toAdd.2) * h0
  have hff : ∀ x, f (L x) = ψ x := fun x => by
    have h : L (L x) = x := Subtype.ext (by
      have hcc : Commute (c * c) (x : G) := congrArg Subtype.val
        (show Commute (⟨c * c, hsq c c hc hc⟩ : A) x from e.injective (by
          rw [map_mul, map_mul, mul_comm])).eq
      show c * (c * x * c⁻¹) * c⁻¹ = x
      rw [show c * (c * (x : G) * c⁻¹) * c⁻¹ = c * c * x * (c * c)⁻¹ by group, hcc.eq]
      group)
    show ψ (L (L x)) = ψ x
    rw [h]
  obtain ⟨x₀, hx₀⟩ : ∃ x, ψ x ≠ 0 := by
    by_contra! h
    have h1 := h (e.symm (.ofAdd (1, 0)))
    have h2 := h (e.symm (.ofAdd (0, 1)))
    simp [ψ] at h1 h2
    exact hp0 (Prod.ext h2 h1)
  obtain ⟨ε, hε, hfψ⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ x, f x = ε * ψ x := by
    have h1 := hcross x₀ (L x₀)
    rw [hff] at h1
    have h1' : f x₀ * f x₀ = ψ x₀ * ψ x₀ := h1.symm
    rcases mul_self_eq_mul_self_iff.1 h1' with e' | e'
    · exact ⟨1, .inl rfl, fun x => mul_left_cancel₀ hx₀ (by rw [hcross x₀ x, e']; ring)⟩
    · exact ⟨-1, .inr rfl, fun x => mul_left_cancel₀ hx₀ (by rw [hcross x₀ x, e']; ring)⟩
  set κ := ψ ⟨c * c, hsq c c hc hc⟩ with hκ
  have hκε : ε * κ = κ := by
    rw [hκ, ← hfψ]
    exact congrArg ψ (Subtype.ext (by
      show c * (c * c) * c⁻¹ = c * c
      group))
  have hci : c⁻¹ ∉ A := fun h => hc (by simpa using inv_mem h)
  let T : G → ℤ := fun g =>
    if h : g ∈ A then 2 * ψ ⟨g, h⟩ else 2 * ψ ⟨g * c⁻¹, hsq g _ h hci⟩ + κ
  let S : G → ℤ := fun g => if g ∈ A then 1 else ε
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hψval : ∀ {x y : G} (hx : x ∈ A) (hy : y ∈ A), x = y → ψ ⟨x, hx⟩ = ψ ⟨y, hy⟩ :=
    fun {x y} _ _ h => by subst h; rfl
  have hmul : ∀ {x y : G} (hx : x ∈ A) (hy : y ∈ A),
      ψ ⟨x * y, mul_mem hx hy⟩ = ψ ⟨x, hx⟩ + ψ ⟨y, hy⟩ := fun {x y} hx hy =>
    hψmul ⟨x, hx⟩ ⟨y, hy⟩
  have hconj : ∀ {y : G} (hy : y ∈ A) (h : c * y * c⁻¹ ∈ A),
      ψ ⟨c * y * c⁻¹, h⟩ = ε * ψ ⟨y, hy⟩ := fun {y} hy h => by
    rw [← hfψ]
    exact congrArg ψ (Subtype.ext (by simp [L]))
  have hcA : ∀ {y : G}, y ∈ A → c * y * c⁻¹ ∈ A := fun hy =>
    Subgroup.Normal.conj_mem inferInstance _ hy c
  refine ⟨S, T, fun g h => ?_, ⟨?_, ?_⟩, fun g => ?_, ?_, x₀.1, x₀.2, ?_, ?_⟩
  · by_cases hg : g ∈ A <;> by_cases hh : h ∈ A
    · simp only [S, T, dif_pos hg, dif_pos hh, dif_pos (mul_mem hg hh), if_pos hg, if_pos hh,
        if_pos (mul_mem hg hh), hmul hg hh]
      exact ⟨by norm_num, by ring⟩
    · have hgh : g * h ∉ A := fun H => hh ((Subgroup.mul_mem_cancel_left _ hg).1 H)
      simp only [S, T, dif_pos hg, dif_neg hh, dif_neg hgh, if_pos hg, if_neg hh, if_neg hgh]
      have h1 := hsq h _ hh hci
      rw [hψval (hsq _ _ hgh hci) (mul_mem hg h1) (by group), hmul hg h1]
      exact ⟨by ring, by ring⟩
    · have hgh : g * h ∉ A := fun H => hg ((Subgroup.mul_mem_cancel_right _ hh).1 H)
      simp only [S, T, dif_neg hg, dif_pos hh, dif_neg hgh, if_neg hg, if_pos hh, if_neg hgh]
      have h1 := hsq g _ hg hci
      rw [hψval (hsq _ _ hgh hci) (mul_mem h1 (hcA hh)) (by group), hmul h1 (hcA hh),
        hconj hh (hcA hh)]
      exact ⟨by ring, by ring⟩
    · have hgh : g * h ∈ A := hsq g h hg hh
      simp only [S, T, dif_neg hg, dif_neg hh, dif_pos hgh, if_neg hg, if_neg hh, if_pos hgh]
      have h1 := hsq g _ hg hci
      have h2 := hsq h _ hh hci
      rw [hψval hgh (mul_mem (mul_mem h1 (hcA h2)) (hsq c c hc hc)) (by group),
        hmul (mul_mem h1 (hcA h2)) (hsq c c hc hc), hmul h1 (hcA h2), hconj h2 (hcA h2), ← hκ]
      exact ⟨hε2.symm, by linear_combination -hκε⟩
  · simp [S]
  · simp [T, ψ, show (⟨1, one_mem A⟩ : A) = 1 from rfl]
  · by_cases hg : g ∈ A
    · exact .inl (if_pos hg)
    · rcases hε with rfl | rfl
      · exact .inl (if_neg hg)
      · refine .inr ⟨if_neg hg, ?_⟩
        simp only [T, dif_neg hg]
        exact dvd_add (dvd_mul_right _ _) ⟨0, by linarith⟩
  · simp [T, ha, hψa]
  · exact if_pos x₀.2
  · simpa [T, x₀.2] using hx₀

variable {X : Type} [TopologicalSpace X]

/-- A class of the boundary with the slope of a fibration is a fibre up to powers. -/
theorem isFibreLike_of_hasSlope {S : Manifold3.SeifertFibration X} {γ : C(Circle, X)}
    (h : HasSlope S γ) : IsFibreLike S γ := by
  obtain ⟨f, g, hf, hfg, hg, hfib⟩ := h
  refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)).comp g, 1, 1,
    one_ne_zero, one_ne_zero, Subtype.val_injective.comp hg, hfib,
    range_subset_iff.2 fun z => (g z).2, ?_⟩
  have h1 : ∀ φ : C(Circle, X), φ.comp (circlePower 1) = φ := fun φ =>
    ContinuousMap.ext fun z => by simp [circlePower]
  rw [h1, h1, show γ = (⟨Subtype.val, continuous_subtype_val⟩ :
    C(manifoldBoundary 3 X, X)).comp f from ContinuousMap.ext fun z => (hf z).symm]
  exact (ContinuousMap.Homotopic.refl _).comp hfg

/-- **A normal cyclic subgroup of a plane group of a small piece is that of a fibre**, up to
powers. -/
theorem exists_seifertFibration_of_normal_plane (hX : IsToralPiece X)
    (hXo : Manifold3.IsOrientableManifold X) (hvb : IsVirtuallyBoundary X)
    (x : manifoldBoundary 3 X)
    (hne : ∃ g h : FundamentalGroup X (x : X), ¬ Commute g h)
    {a : FundamentalGroup X (x : X)} (hinf : ¬ IsOfFinOrder a)
    (ha : a ∈ (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) x).range)
    (hn : ∀ g, g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹) :
    ∃ (S : Manifold3.SeifertFibration X) (h : FundamentalGroup X (x : X)) (i j : ℤ),
      NormalSurfaces.TorusFamily.IsOrbitClass S h ∧ i ≠ 0 ∧ j ≠ 0 ∧ h ^ j = a ^ i := by
  classical
  set ι := FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) x
  obtain ⟨u₀, w₀, huw, htwo, ⟨g₀, hg₀⟩, -⟩ := exists_two_planes hX hvb hne
  let u : Piece (x : X) (manifoldBoundary 3 X) := Piece.of x.2 (qmk (Path.refl (x : X)))
  have hst : stabilizer (FundamentalGroup X (x : X)) u = ι.range := Subgroup.ext fun g => by
    rw [mem_stabilizer_iff, Piece.smul_mk_eq_iff]
    unfold Canon.CharacterVariety.pi1Image
    rw [MonoidHom.range_comp, Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [show (fundamentalGroupMulEquivOfPath (Path.refl (x : X))).symm.toMonoidHom y = y from
        (MulEquiv.symm_apply_eq _).2
          (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl y).symm]
      exact hy
    · exact fun hy => ⟨g, hy, (MulEquiv.symm_apply_eq _).2
        (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl g).symm⟩
  have hidx : ι.range.index = 2 := by
    rw [← hst]
    refine (MulAction.index_stabilizer _ u).trans ?_
    have horb : orbit (FundamentalGroup X (x : X)) u = {u₀, w₀} := Set.ext fun z => by
      refine ⟨fun _ => htwo z, fun hz => ?_⟩
      rcases htwo u with hu | hu <;> rcases hz with rfl | rfl <;> rw [hu]
      exacts [mem_orbit_self _, ⟨g₀, hg₀⟩, ⟨g₀⁻¹, by rw [← hg₀]; exact inv_smul_smul g₀ _⟩,
        mem_orbit_self _]
    exact (congrArg Set.ncard horb).trans (Set.ncard_pair huw)
  obtain ⟨eA⟩ := hX.nonempty_mulEquiv x
  let e : ι.range ≃* Multiplicative (ℤ × ℤ) :=
    (MonoidHom.ofInjective (hX.isPi1Injective x)).symm.trans eA
  obtain ⟨σ, τ, hmul, ⟨hσ1, hτ1⟩, hpar, hτa, b, hb, hσb, hτb⟩ := exists_affine_action ι.range e
    hidx ha (fun h => hinf (h ▸ IsOfFinOrder.one)) hn
  let _ : MulAction (FundamentalGroup X (x : X)) ℤ :=
    { smul := fun g n => σ g * n + τ g
      one_smul := fun n => show σ 1 * n + τ 1 = n by rw [hσ1, hτ1]; ring
      mul_smul := fun g h n => show σ (g * h) * n + τ (g * h) = σ g * (σ h * n + τ h) + τ g by
        rw [(hmul g h).1, (hmul g h).2]; ring }
  have hsmul : ∀ (g : FundamentalGroup X (x : X)) (n : ℤ), g • n = σ g * n + τ g := fun _ _ => rfl
  have hnormal : (Subgroup.zpowers a).Normal := ⟨fun y hy g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    rw [← conj_zpow]
    rcases hn g with h | h <;> rw [h]
    exacts [Subgroup.zpow_mem _ (Subgroup.mem_zpowers a) k,
      Subgroup.zpow_mem _ (inv_mem (Subgroup.mem_zpowers a)) k]⟩
  obtain ⟨A, p, m, k, hA, -, hm, hk, hrel⟩ := exists_essentialAnnulus_of_action hX x a hinf
    hnormal one_ne_zero (n := 1) (by rwa [zpow_one]) Canon.isTree_intLine
    (fun g y z hyz => by
      rw [Canon.intLine_adj_iff] at hyz ⊢
      rw [hsmul, hsmul]
      rcases hpar g with h | ⟨h, -⟩ <;> rw [h] <;> omega)
    (fun g y z hyz h1 h2 => by
      rw [Canon.intLine_adj_iff] at hyz
      rw [hsmul] at h1 h2
      rcases hpar g with h | ⟨h, hd⟩ <;> rw [h] at h1 h2 <;> omega)
    ⟨0, by rw [zpow_one, hsmul, hτa, mul_zero, add_zero]⟩
    ⟨b, hb, fun n h => hτb (by rw [hsmul, hσb] at h; omega)⟩
  obtain ⟨S, hS0, -⟩ := exists_hasSlope_of_isGeomAtoroidal hX hXo
    (isGeomAtoroidal_of_isVirtuallyBoundary hX hvb) A hA
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  obtain ⟨h, hh⟩ := exists_isOrbitClass S (x : X)
  obtain ⟨g, l, n, hn0, hg, hfib, hgb, hl⟩ := exists_path_fibre_of_isOrbitClass hX hh
  let rim : C(Circle, X) := A.comp (ContinuousMap.id Circle |>.prodMk (.const Circle 0))
  obtain ⟨M, N, hM, hN, hMN⟩ := exists_zpow_eq_zpow_of_isFibreLike
    (γ := rim) (isFibreLike_of_hasSlope hS0) (isFibreLike_fibre hg hfib hgb) (p.symm.trans l)
  refine ⟨S, h, k * M * n, N * m, hh, mul_ne_zero (mul_ne_zero hk hM) hn0, mul_ne_zero hN hm,
    (fundamentalGroupMulEquivOfPath l).injective ?_⟩
  have key : fundamentalGroupMulEquivOfPath l (a ^ (k * M)) = curveClass g ^ (N * m) := by
    calc fundamentalGroupMulEquivOfPath l (a ^ (k * M))
        = fundamentalGroupMulEquivOfPath (p.symm.trans l)
            (fundamentalGroupMulEquivOfPath p (a ^ k) ^ M) := by
          rw [← map_zpow, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
            FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply, zpow_mul]
      _ = fundamentalGroupMulEquivOfPath (p.symm.trans l) ((curveClass rim ^ M) ^ m) := by
          rw [← zpow_mul, mul_comm, zpow_mul]; exact congrArg _ (congrArg (· ^ M) hrel.symm)
      _ = curveClass g ^ (N * m) :=
          (map_zpow _ _ _).trans ((congrArg (· ^ m) hMN).trans (zpow_mul _ _ _).symm)
  rw [zpow_mul a, map_zpow _ (a ^ (k * M)), key, map_zpow, hl, ← zpow_mul, ← zpow_mul]
  congr 1
  ring

end LowDimensionalTopology.Chambers

end
