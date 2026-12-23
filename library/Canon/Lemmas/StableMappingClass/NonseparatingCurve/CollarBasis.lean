/-
A free basis of a surface cut along a non-separating circle.
-/
import Canon.Lemmas.FundamentalGroup.CircleMapDegree
import Canon.Lemmas.FundamentalGroup.HoledTorus
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.StableMappingClass.NonseparatingCurve.HandleAction
import Canon.Lemmas.StableMappingClass.SeparatingCurve.BorderPiece

/-!
# The free group cut along a non-separating circle

Let a space be cut along the middle of a collar of a circle, the rest retracting onto a piece of
type `(k, 3, 0)` so that the two sides of the collar go to two of its boundary circles.  By van
Kampen's theorem for a collar the group of the space is free on `1 + k` handles: `a 0` is one side
of the collar, `b 0` crosses it once, the other handles lie off it, and the third circle of the
piece is the surface relator up to inversion and conjugation by an element of the complement.

## Main results

* `StableMappingClass.forall_mem_zpowers_circleClass_id`: the circle goes round itself once;
* `StableMappingClass.exists_mulEquiv_handle`: the basis.
-/

open Set Function Topology

noncomputable section

namespace StableMappingClass

open Surface FundamentalGroup VanKampen
open Surface.Johnson (genA genB)
open scoped commutatorElement

/-- The loop once round the circle generates its fundamental group. -/
theorem forall_mem_zpowers_circleClass_id (α : FundamentalGroup Circle 1) :
    α ∈ Subgroup.zpowers (circleClass (ContinuousMap.id Circle)) :=
  forall_mem_zpowers_of_homotopyEquiv_circle (ContinuousMap.HomotopyEquiv.refl Circle)
    (circleLoop (ContinuousMap.id Circle)) ⟨fun t : unitInterval => 2 * Real.pi * (t : ℝ),
      by fun_prop⟩ (fun t => rfl) (by simp) α

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] {k : ℕ} {U : Set M}
  {Φ : Circle × ℝ → M}

/-- **The basis cut along a non-separating circle.** -/
theorem exists_mulEquiv_handle (hΦ : IsOpenEmbedding Φ) (hU : IsOpen U) (hUc : IsPathConnected U)
    (hcut : Uᶜ = Φ '' {z : Circle × ℝ | z.2 = 0})
    (ip im : C(Circle, U)) (hip : ∀ z, (ip z : M) = Φ (z, 1)) (him : ∀ z, (im z : M) = Φ (z, -1))
    (j : C(W, U)) (r : C(U, W)) (hrj : r.comp j = ContinuousMap.id W)
    (hW : IsOfType W k 3 0) (δ : C(Circle, W))
    (hjr : (j.comp r).HomotopicRel (ContinuousMap.id U) {j (δ 1)})
    (hi₀ : Injective (r.comp ip)) (hi₁ : Injective (r.comp im)) (hiδ : Injective δ)
    (hb : ∀ z, ¬ IsPlanarAt (r (ip z)) ∧ ¬ IsPlanarAt (r (im z)) ∧ ¬ IsPlanarAt (δ z))
    (hd₀ : Disjoint (range (r.comp ip)) (range (r.comp im)))
    (hd₁ : Disjoint (range (r.comp ip)) (range δ)) (hd₂ : Disjoint (range (r.comp im)) (range δ))
    (δp : Path (j (δ 1)) (ip 1)) (δm : Path (j (δ 1)) (im 1))
    (hab : ∀ Ψ : FundamentalGroup M (j (δ 1) : M) →* Multiplicative ℤ,
      Ψ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (j (δ 1))
        (mapOfEq j rfl (circleClass δ))) = 1) :
    ∃ (θ : FreeGroup (Fin (1 + k) ⊕ Fin (1 + k)) ≃* FundamentalGroup M (j (δ 1) : M))
      (d₀ d₁ q : FundamentalGroup U (j (δ 1))) (ε η : ℤˣ),
      let ι : FundamentalGroup U (j (δ 1)) →* FundamentalGroup M (j (δ 1) : M) :=
        FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (j (δ 1))
      θ (genA (Fin.castAdd k 0)) =
          ι d₀ * ι (pushHom ip δp (circleClass (ContinuousMap.id Circle))) ^ (ε : ℤ) * (ι d₀)⁻¹ ∧
        θ (genB (Fin.castAdd k 0)) = ι d₁ * fromPath (Path.Homotopic.Quotient.mk
          (crossLoop hΦ.continuous ip im hip him δp δm)) * (ι d₀)⁻¹ ∧
        (∀ u, ∃ p, θ (lastHandles 1 k u) = ι p) ∧
        θ (surfaceRelator (1 + k)) =
          ι q * ι (mapOfEq j rfl (circleClass δ)) ^ (η : ℤ) * (ι q)⁻¹ := by
  classical
  set ι : FundamentalGroup U (j (δ 1)) →* FundamentalGroup M (j (δ 1) : M) :=
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (j (δ 1)) with hι
  have hrw : r (j (δ 1)) = δ 1 := DFunLike.congr_fun hrj (δ 1)
  let jW : FundamentalGroup W (δ 1) →* FundamentalGroup U (j (δ 1)) := mapOfEq j rfl
  let rU : FundamentalGroup U (j (δ 1)) →* FundamentalGroup W (δ 1) := mapOfEq r hrw
  have hjrU : ∀ x, jW (rU x) = x := fun x =>
    (DFunLike.congr_fun (mapOfEq_comp r j hrw rfl (congrArg j hrw)) x).trans
      (DFunLike.congr_fun (mapOfEq_eq_id_of_homotopicRel hjr _) x)
  have hrjW : ∀ y, rU (jW y) = y := fun y => by
    refine (DFunLike.congr_fun (mapOfEq_comp j r rfl hrw hrw) y).trans ?_
    simp only [hrj]
    exact DFunLike.congr_fun (mapOfEq_eq_id_of_homotopicRel (ContinuousMap.HomotopicRel.refl _)
      _) y
  set v := fromPath (Path.Homotopic.Quotient.mk (crossLoop hΦ.continuous ip im hip him δp δm))
  set gen : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle) with hgen
  set cp := pushHom ip δp gen
  set cm := pushHom im δm gen
  have hrel : v * ι cp * v⁻¹ = ι cm :=
    crossLoop_mul_map_pushHom hΦ hUc hcut ip im hip him δp δm gen
  -- the circles in a basis of the piece
  let γ : Fin 3 → C(Circle, W) := ![r.comp ip, r.comp im, δ]
  obtain ⟨κ, hκ⟩ := exists_mulEquiv_circles (m := 2) hW γ
    (by intro i; fin_cases i; exacts [hi₀, hi₁, hiδ])
    (by intro i z; fin_cases i; exacts [(hb z).1, (hb z).2.1, (hb z).2.2])
    (by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | skip
      exacts [hd₀, hd₁, hd₀.symm, hd₂, hd₁.symm, hd₂.symm]) (δ 1)
  have hword : ∀ (i : Fin 3) (g : FundamentalGroup W (δ 1)), RepresentsLoop g (γ i) →
      ∃ (c : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2)) (e : ℤˣ),
        κ g = c * peripheralWord k 2 i ^ (e : ℤ) * c⁻¹ := by
    intro i g hg
    obtain ⟨e, y, hy, hye⟩ := hκ i
    obtain ⟨c, hc⟩ := isConj_iff.1 (hy.isConj hg)
    exact ⟨κ c, e, by rw [← hc, map_mul, map_mul, map_inv, hye]⟩
  have hrep : ∀ (i : C(Circle, U)) (d : Path (j (δ 1)) (i 1)),
      RepresentsLoop (rU (pushHom i d gen)) (r.comp i) := fun i d =>
    (((representsLoop_mulEquivOfPath_iff d.symm).2
      ((representsLoop_circleClass (ContinuousMap.id Circle)).map i)).map_of_eq r hrw)
  obtain ⟨c₀, e₀, hc₀⟩ := hword 0 _ (hrep ip δp)
  obtain ⟨c₁, e₁, hc₁⟩ := hword 1 _ (hrep im δm)
  obtain ⟨c₂, e₂, hc₂⟩ := hword 2 _ (representsLoop_circleClass δ)
  have hp₀ : peripheralWord k 2 0 = FreeGroup.of (Sum.inr 0) := peripheralWord_castSucc k 2 0
  have hp₁ : peripheralWord k 2 1 = FreeGroup.of (Sum.inr 1) := peripheralWord_castSucc k 2 1
  have hp₂ : peripheralWord k 2 2 = (FreeGroup.map Sum.inl (surfaceRelator k) *
      (FreeGroup.of (Sum.inr 0) * FreeGroup.of (Sum.inr 1)))⁻¹ := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, peripheralWord_last]
    simp [List.ofFn_succ]
  -- extending along the collar needs one relation
  have hext : ∀ {H : Type} [Group H] (F : FundamentalGroup U (j (δ 1)) →* H) (h : H),
      h * F cp * h⁻¹ = F cm →
      ∃ Ψ : FundamentalGroup M (j (δ 1) : M) →* H, Ψ.comp ι = F ∧ Ψ v = h := by
    intro H _ F h hh
    refine exists_monoidHom_of_collar hΦ hU hUc hcut ip im hip him δp δm F h fun β => ?_
    obtain ⟨n, rfl⟩ := forall_mem_zpowers_circleClass_id β
    change h * F (pushHom ip δp (gen ^ n)) * h⁻¹ = F (pushHom im δm (gen ^ n))
    simp only [map_zpow]
    rw [← conj_zpow, hh]
  -- the sides run oppositely
  obtain rfl : e₁ = -e₀ := by
    let s : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift (Sum.elim (fun _ => 1) ![Multiplicative.ofAdd (e₀ : ℤ),
        Multiplicative.ofAdd (e₁ : ℤ)])
    have hconj : ∀ c x : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2), s (c * x * c⁻¹) = s x :=
      fun c x => by rw [map_mul, map_mul, map_inv, mul_comm (s c), mul_inv_cancel_right]
    obtain ⟨Ψ, hΨ, -⟩ := hext ((s.comp κ.toMonoidHom).comp rU) 1 (by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, cp, cm, hc₀, hc₁, hconj,
        map_zpow, hp₀, hp₁, one_mul, inv_one, mul_one]
      apply Multiplicative.toAdd.injective
      simp [s, ← Units.val_mul])
    have h := hab Ψ
    change (Ψ.comp ι) (jW (circleClass δ)) = 1 at h
    rw [hΨ, MonoidHom.comp_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, hrjW, hc₂, hconj, map_zpow, hp₂, map_inv, map_mul] at h
    have h0 : s (FreeGroup.map Sum.inl (surfaceRelator k)) = 1 := by
      rw [← MonoidHom.comp_apply, show s.comp (FreeGroup.map Sum.inl) = 1 by ext x; simp [s]]
      rfl
    rw [h0, one_mul] at h
    have h' : -(e₁ : ℤ) + -(e₀ : ℤ) = 0 := by
      simpa [s] using congrArg Multiplicative.toAdd h
    refine Units.ext ?_
    rw [Units.val_neg]
    linarith
  -- the two homomorphisms
  let T : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2) →* FundamentalGroup M (j (δ 1) : M) :=
    (ι.comp jW).comp κ.symm.toMonoidHom
  have hT : ∀ x, T (κ (rU x)) = ι x := fun x => by simp [T, hjrU]
  have hT₀ : ι cp = T c₀ * T (FreeGroup.of (Sum.inr 0)) ^ (e₀ : ℤ) * (T c₀)⁻¹ := by
    rw [← hT, hc₀, map_mul, map_mul, map_inv, map_zpow, hp₀]
  have hT₁ : ι cm = T c₁ * T (FreeGroup.of (Sum.inr 1)) ^ (-(e₀ : ℤ)) * (T c₁)⁻¹ := by
    rw [← hT, hc₁, map_mul, map_mul, map_inv, map_zpow, hp₁, Units.val_neg]
  have hee : (e₀ : ℤ) * e₀ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  set w := (T c₁)⁻¹ * v * T c₀ with hw
  have hw₁ : w * (T (FreeGroup.of (Sum.inr 0)))⁻¹ * w⁻¹ = T (FreeGroup.of (Sum.inr 1)) := by
    have h1 : w * T (FreeGroup.of (Sum.inr 0)) ^ (e₀ : ℤ) * w⁻¹ =
        T (FreeGroup.of (Sum.inr 1)) ^ (-(e₀ : ℤ)) := by
      rw [hT₀, hT₁] at hrel
      have h2 := congrArg (fun x => (T c₁)⁻¹ * x * T c₁) hrel
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h2
      simp only [hw, mul_inv_rev, inv_inv, mul_assoc]
      exact h2
    have h2 := congrArg (fun x => x ^ (-(e₀ : ℤ))) h1
    simp only [← zpow_mul, conj_zpow, hee, mul_neg] at h2
    simpa using h2
  let σ : FreeGroup ((Fin k ⊕ Fin k) ⊕ Fin 2) →* FreeGroup (Fin (1 + k) ⊕ Fin (1 + k)) :=
    FreeGroup.lift (Sum.elim (fun x => lastHandles 1 k (FreeGroup.of x))
      ![genA (Fin.castAdd k 0), genB (Fin.castAdd k 0) * (genA (Fin.castAdd k 0))⁻¹ *
        (genB (Fin.castAdd k 0))⁻¹])
  let θ : FreeGroup (Fin (1 + k) ⊕ Fin (1 + k)) →* FundamentalGroup M (j (δ 1) : M) :=
    FreeGroup.lift (Sum.elim
      (Fin.addCases (fun _ => T (FreeGroup.of (Sum.inr 0)))
        fun i => T (FreeGroup.of (Sum.inl (Sum.inl i))))
      (Fin.addCases (fun _ => w) fun i => T (FreeGroup.of (Sum.inl (Sum.inr i)))))
  have hθA : θ (genA (Fin.castAdd k 0)) = T (FreeGroup.of (Sum.inr 0)) := by
    simp [θ, Surface.Johnson.genA]
  have hθB : θ (genB (Fin.castAdd k 0)) = w := by simp [θ, Surface.Johnson.genB]
  have hθσ : ∀ x, θ (σ x) = T x := fun x => by
    suffices h : θ.comp σ = T from DFunLike.congr_fun h x
    ext (y | y)
    · rcases y with i | i <;> simp [σ, θ, lastHandles]
    · fin_cases y
      · simpa [σ] using hθA
      · simpa [σ, hθA, hθB] using hw₁
  obtain ⟨Ψ, hΨι, hΨv⟩ := hext ((σ.comp κ.toMonoidHom).comp rU)
    (σ c₁ * genB (Fin.castAdd k 0) * (σ c₀)⁻¹) (by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, cp, cm, hc₀, hc₁, map_mul,
        map_inv, map_zpow, hp₀, hp₁, Units.val_neg]
      simp only [σ, FreeGroup.lift_apply_of, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, zpow_neg, conj_zpow, mul_inv_rev, inv_inv, inv_zpow]
      group)
  have hΨT : ∀ x, Ψ (T x) = σ x := fun x => by
    show (Ψ.comp ι) (jW (κ.symm x)) = _
    rw [hΨι]
    simp [hrjW]
  have hl : Ψ.comp θ = MonoidHom.id _ := by
    ext (x | x) <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) x
    · rw [Subsingleton.elim i 0]
      simpa [hΨT, σ, Surface.Johnson.genA] using congrArg Ψ hθA
    · simp [θ, hΨT, σ, lastHandles]
    · rw [Subsingleton.elim i 0, MonoidHom.comp_apply]
      show Ψ (θ (genB (Fin.castAdd k 0))) = genB (Fin.castAdd k 0)
      rw [hθB, hw, map_mul, map_mul, map_inv, hΨT, hΨT, hΨv]
      group
    · simp [θ, hΨT, σ, lastHandles]
  have hr' : θ.comp Ψ = MonoidHom.id _ := by
    refine monoidHom_ext_of_collar hΦ hU hUc hcut ip im hip him δp δm (MonoidHom.ext fun x => ?_) ?_
    · show θ ((Ψ.comp ι) x) = ι x
      rw [hΨι]
      exact (hθσ _).trans (hT x)
    · show θ (Ψ v) = v
      rw [hΨv, map_mul, map_mul, map_inv, hθσ, hθσ, hθB, hw]
      group
  have hTι : ∀ x, ι (jW (κ.symm x)) = T x := fun _ => rfl
  refine ⟨MonoidHom.toMulEquiv θ Ψ hl hr', jW (κ.symm c₀⁻¹), jW (κ.symm c₁⁻¹),
    jW (κ.symm (FreeGroup.of (Sum.inr 0) * FreeGroup.of (Sum.inr 1) * c₂⁻¹)), e₀, -e₂,
    ?_, ?_, fun u => ⟨jW (κ.symm (FreeGroup.map Sum.inl u)), ?_⟩, ?_⟩
  · rw [MonoidHom.toMulEquiv_apply, hTι, hθA, hT₀, map_inv, conj_zpow, ← zpow_mul, hee, zpow_one]
    group
  · rw [MonoidHom.toMulEquiv_apply, hTι, hTι, hθB, hw, map_inv, map_inv, inv_inv]
  · rw [MonoidHom.toMulEquiv_apply, hTι]
    have h : θ.comp (lastHandles 1 k) = T.comp (FreeGroup.map Sum.inl) := by
      ext (i | i) <;> simp [θ, lastHandles]
    exact DFunLike.congr_fun h u
  · rw [MonoidHom.toMulEquiv_apply, hTι]
    have hσ : σ (peripheralWord k 2 2)⁻¹ = lastHandles 1 k (surfaceRelator k) *
        ⁅genA (Fin.castAdd k (0 : Fin 1)), genB (Fin.castAdd k (0 : Fin 1))⁆ := by
      have h : σ.comp (FreeGroup.map Sum.inl) = lastHandles 1 k := by
        ext x; simp [σ]
      rw [hp₂, inv_inv, map_mul, ← MonoidHom.comp_apply, h]
      simp [σ, commutatorElement_def, mul_assoc]
    have hrel' : surfaceRelator (1 + k) =
        σ (FreeGroup.of (Sum.inr (0 : Fin 2)) * FreeGroup.of (Sum.inr (1 : Fin 2))) *
          σ (peripheralWord k 2 2)⁻¹ *
          (σ (FreeGroup.of (Sum.inr (0 : Fin 2)) * FreeGroup.of (Sum.inr (1 : Fin 2))))⁻¹ := by
      rw [hσ, surfaceRelator_one_add k]
      simp [σ, commutatorElement_def, mul_assoc]
    have hδ : ι (jW (circleClass δ)) =
        T c₂ * T (peripheralWord k 2 2) ^ (e₂ : ℤ) * (T c₂)⁻¹ := by
      rw [← hT, hrjW, hc₂, map_mul, map_mul, map_inv, map_zpow]
    have hee₂ : (e₂ : ℤ) * e₂ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [hrel', map_mul, map_mul, map_inv]
    simp only [← map_inv σ, hθσ]
    change _ = _ * ι (jW (circleClass δ)) ^ ((-e₂ : ℤˣ) : ℤ) * _
    rw [hδ, conj_zpow, ← zpow_mul, Units.val_neg,
      mul_neg, hee₂]
    simp only [map_mul, map_inv]
    group

end StableMappingClass
