import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Beads
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Project

/-!
# Commutators of two beads on the same legs

Viewed from a leg, a bead on two legs is the R-matrix with that leg first or the inverse of the
one with that leg second. Commutators of two of these sharing only that leg give those of two on
the same pair of legs: conjugation by one of them on a pair is conjugation in two spare legs
followed by merging.

## Main definitions

* `Canon.FormalQuantumGroup.bead₁`: the two beads seen from their first leg.

## Main statements

* `Canon.FormalQuantumGroup.merge_merge_conj`: conjugation on a pair through two spare legs.
* `Canon.FormalQuantumGroup.commutator_bead₁_mem`: commutators on the same pair of legs.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {m N : ℕ}

/-- The two beads on the legs `p`, `q` seen from `p`: the R-matrix with `p` first, or the inverse
of the R-matrix with `p` second. -/
def bead₁ (p q : Fin N) (e : Bool) : (RootPower D.a d N)ˣ :=
  if e then legBead h p q else (legBead h q p)⁻¹

/-- A bead seen from its other leg is the inverse of one seen from that leg. -/
theorem bead₁_swap (p q : Fin N) (e : Bool) : bead₁ h q p e = (bead₁ h p q !e)⁻¹ := by
  cases e <;> simp [bead₁]

theorem bead₁_mem (p q : Fin N) (e : Bool) :
    (bead₁ h p q e : RootPower D.a d N) ∈ legSupp D.a d {p, q} ∧
      (↑(bead₁ h p q e)⁻¹ : RootPower D.a d N) ∈ legSupp D.a d {p, q} := by
  cases e
  · rw [Finset.pair_comm]
    simpa [bead₁, and_comm] using legBead_mem h q p
  · simpa [bead₁] using legBead_mem h p q

/-- Placing a bead places its legs. -/
theorem map_rootPlace_legBead (σ : Fin m ↪ Fin N) (p q : Fin m) :
    Units.map (rootPlace D.a d σ).toMonoidHom (legBead h p q) = legBead h (σ p) (σ q) := by
  refine Units.ext ?_
  by_cases hpq : p = q
  · subst hpq
    rw [Units.coe_map, coe_legBead_self, coe_legBead_self]
    exact rootPlace_rootPlace _ _ _
  · rw [Units.coe_map, coe_legBead_of_ne h hpq, coe_legBead_of_ne h (σ.injective.ne hpq)]
    refine (rootPlace_rootPlace _ _ _).trans ?_
    congr 2
    ext i
    fin_cases i <;> rfl

theorem map_rootPlace_bead₁ (σ : Fin m ↪ Fin N) (p q : Fin m) (e : Bool) :
    Units.map (rootPlace D.a d σ).toMonoidHom (bead₁ h p q e) = bead₁ h (σ p) (σ q) e := by
  unfold bead₁
  split
  · exact map_rootPlace_legBead h σ p q
  · rw [map_inv, map_rootPlace_legBead h σ q p]

/-- Merging renames the leg behind in a bead seen from a leg. -/
theorem rootMerge_bead₁ {a b p q : Fin N} (hab : a ≠ b) (hp : p ≠ a) (hq : q ≠ a) (hpq : p ≠ q)
    (e : Bool) :
    rootMerge D.a d a b (bead₁ h p q e : RootPower D.a d N) =
        bead₁ h (if p = b then a else p) (if q = b then a else q) e ∧
      rootMerge D.a d a b (↑(bead₁ h p q e)⁻¹ : RootPower D.a d N) =
        ↑(bead₁ h (if p = b then a else p) (if q = b then a else q) e)⁻¹ := by
  have key : ∀ {p q : Fin N}, p ≠ a → q ≠ a → p ≠ q →
      rootMerge D.a d a b (legBead h p q : RootPower D.a d N) =
          legBead h (if p = b then a else p) (if q = b then a else q) ∧
        rootMerge D.a d a b (↑(legBead h p q)⁻¹ : RootPower D.a d N) =
          ↑(legBead h (if p = b then a else p) (if q = b then a else q))⁻¹ := by
    intro p q hp hq hpq
    have hne : (if p = b then a else p) ≠ if q = b then a else q := by
      split_ifs with h₁ h₂ <;> simp_all [Ne.symm]
    have hmove : ∀ x : RootPower D.a d 2,
        rootMerge D.a d a b (rootPlace D.a d (pairLeg hpq) x) =
          rootPlace D.a d (pairLeg hne) x :=
      rootMerge_rootPlace hab _ _ (fun i ↦ by fin_cases i <;> simp [hp, hq])
        (fun i ↦ by fin_cases i <;> rfl)
    simp only [legBead, dif_neg hpq, dif_neg hne]
    exact ⟨hmove _, hmove _⟩
  cases e
  · simpa [bead₁, and_comm] using key hq hp hpq.symm
  · simpa [bead₁] using key hp hq hpq

/-- Merging is linear. -/
def rootMergeLinear {a b : Fin N} (hab : a ≠ b) :
    RootPower D.a d N →ₗ[PowerSeries k] RootPower D.a d N :=
  { rootMerge D.a d a b with map_smul' := rootMerge_smul hab }

omit [Fintype I] [DecidableEq I] in
theorem rootMergeLinear_apply {a b : Fin N} (hab : a ≠ b) (x : RootPower D.a d N) :
    rootMergeLinear hab x = rootMerge D.a d a b x := rfl

variable {p q r s : Fin N} (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
  (hrs : r ≠ s)

include hpq hps hqr hqs hrs in
/-- Conjugation by a bead on a pair of legs is conjugation by two copies of it through spare legs,
followed by merging. -/
theorem merge_merge_conj (e : Bool) (x : RootPower D.a d 2) :
    rootMerge D.a d p s (rootMerge D.a d r q
        ((bead₁ h p r e : RootPower D.a d N) * bead₁ h s q e * rootPlace D.a d (pairLeg hpq) x *
          ↑(bead₁ h s q e)⁻¹ * ↑(bead₁ h p r e)⁻¹)) =
      (bead₁ h p r e : RootPower D.a d N) * rootPlace D.a d (pairLeg hpr) x *
        ↑(bead₁ h p r e)⁻¹ := by
  set A := bead₁ h p r e with hA
  set B := bead₁ h s q e with hB
  let F : RootPower D.a d 2 →ₗ[PowerSeries k] RootPower D.a d N :=
    rootMergeLinear hps ∘ₗ rootMergeLinear hqr.symm ∘ₗ
      LinearMap.mulRight (PowerSeries k) (↑B⁻¹ * ↑A⁻¹ : RootPower D.a d N) ∘ₗ
      LinearMap.mulLeft (PowerSeries k) ((A : RootPower D.a d N) * B) ∘ₗ
      (rootPlace D.a d (pairLeg hpq)).toLinearMap
  let G : RootPower D.a d 2 →ₗ[PowerSeries k] RootPower D.a d N :=
    LinearMap.mulRight (PowerSeries k) (↑A⁻¹ : RootPower D.a d N) ∘ₗ
      LinearMap.mulLeft (PowerSeries k) (A : RootPower D.a d N) ∘ₗ
      (rootPlace D.a d (pairLeg hpr)).toLinearMap
  suffices hFG : F = G by
    have := LinearMap.congr_fun hFG x
    simpa [F, G, rootMergeLinear_apply, mul_assoc] using this
  refine linearMap_ext_pair fun x y ↦ ?_
  set xp := rootPlace D.a d (singleLeg p) x
  set yq := rootPlace D.a d (singleLeg q) y
  set yr := rootPlace D.a d (singleLeg r) y
  have hpair : ∀ {a b : Fin N} (hab : a ≠ b),
      rootPlace D.a d (pairLeg hab) (rootPlace D.a d (singleLeg 0) x *
          rootPlace D.a d (singleLeg 1) y) =
        rootPlace D.a d (singleLeg a) x * rootPlace D.a d (singleLeg b) y := fun hab ↦ by
    rw [map_mul, rootPlace_rootPlace, rootPlace_rootPlace]
    congr 3
  have hone : ∀ {t : Fin N} (z : RootPower D.a d 1),
      rootPlace D.a d (singleLeg t) z ∈ legSupp D.a d {t} := fun z ↦
    legSupp_mono (by intro i; simp) (rootPlace_mem_legSupp _ z)
  have hAm := bead₁_mem h p r e
  have hBm := bead₁_mem h s q e
  have hsub : ({p} : Finset (Fin N)) ≤ {p, r} := by simp
  -- the conjugates of the two legs
  set X := (A : RootPower D.a d N) * xp * ↑A⁻¹ with hX
  set Y := (B : RootPower D.a d N) * yq * ↑B⁻¹ with hY
  have hXm : X ∈ legSupp D.a d {p, r} :=
    mul_mem (mul_mem hAm.1 (legSupp_mono hsub (hone x))) hAm.2
  have hYm : Y ∈ legSupp D.a d {s, q} :=
    mul_mem (mul_mem hBm.1 (legSupp_mono (by simp) (hone y))) hBm.2
  have hBx : Commute (B : RootPower D.a d N) xp :=
    commute_of_mem_legSupp (by simp [hps, hpq]) hBm.1 (hone x)
  have hAY : Commute (↑A⁻¹ : RootPower D.a d N) Y :=
    commute_of_mem_legSupp (by simp [hps.symm, hpq.symm, hrs.symm, hqr])
      hAm.2 hYm
  have split : (A : RootPower D.a d N) * B * (xp * yq) * (↑B⁻¹ * ↑A⁻¹) = X * Y := by
    calc (A : RootPower D.a d N) * B * (xp * yq) * (↑B⁻¹ * ↑A⁻¹)
        = A * (B * xp) * yq * ↑B⁻¹ * ↑A⁻¹ := by simp only [mul_assoc]
      _ = A * xp * (Y * ↑A⁻¹) := by rw [hBx.eq]; simp only [hY, mul_assoc]
      _ = X * Y := by rw [← hAY.eq, hX]; simp only [mul_assoc]
  -- the leg `q` behind `r`
  have hm₁ : rootMerge D.a d r q Y =
      (bead₁ h s r e : RootPower D.a d N) * yr * ↑(bead₁ h s r e)⁻¹ := by
    have hr : r ∉ ({s, q} : Finset (Fin N)) := by simp [hrs, hqr.symm]
    have hy : rootMerge D.a d r q yq = yr :=
      rootMerge_rootPlace hqr.symm _ _ (fun _ ↦ hqr) (fun _ ↦ by simp) _
    have hbead := rootMerge_bead₁ h hqr.symm hrs.symm hqr hqs.symm e
    rw [hY, rootMerge_mul_right _ hqr.symm hBm.2 hr,
      rootMerge_mul_right _ hqr.symm (hone y) (by simpa using hqr.symm), hy, hB, hbead.1, hbead.2,
      if_neg hqs.symm, if_pos rfl]
  set Z := (bead₁ h s r e : RootPower D.a d N) * yr * ↑(bead₁ h s r e)⁻¹ with hZ
  have hsr := bead₁_mem h s r e
  have hZm : Z ∈ legSupp D.a d {s, r} :=
    mul_mem (mul_mem hsr.1 (legSupp_mono (by simp) (hone y))) hsr.2
  -- the leg `s` behind `p`
  have hm₂ : rootMerge D.a d p s Z = (A : RootPower D.a d N) * yr * ↑A⁻¹ := by
    have hp : p ∉ ({s, r} : Finset (Fin N)) := by simp [hps, hpr]
    have hy : rootMerge D.a d p s yr = yr :=
      rootMerge_rootPlace hps _ _ (fun _ ↦ hpr.symm) (fun _ ↦ (if_neg hrs).symm) _
    have hbead := rootMerge_bead₁ h hps hps.symm hpr.symm hrs.symm e
    rw [hZ, rootMerge_mul_right _ hps hsr.2 hp,
      rootMerge_mul_right _ hps (hone y) (by simpa using hpr), hy, hbead.1, hbead.2, if_pos rfl,
      if_neg hrs]
  simp only [F, G, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply, rootMergeLinear_apply, hpair]
  change rootMerge D.a d p s (rootMerge D.a d r q
      ((A : RootPower D.a d N) * B * (xp * yq) * (↑B⁻¹ * ↑A⁻¹))) = A * (xp * yr) * ↑A⁻¹
  rw [split, rootMerge_mul_left _ hqr.symm hXm (by simp [hpq.symm, hqr]), hm₁,
    rootMerge_mul_right _ hps hZm (by simp [hps, hpr]), hm₂,
    show rootMerge D.a d p s X = X by
      simpa [rootMerge_one] using rootMerge_mul_left 1 hps hXm (by simp [hps.symm, hrs.symm])]
  simp only [hX, mul_assoc, Units.inv_mul_cancel_left]

variable (h1 : (1 : RootPower D.a d 1) ∈ coreTensorPower D d w h 1)
  (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
    x * y ∈ coreTensorPower D d w h 1)
  (hconj : ∀ (n : ℕ) (a b : Fin n), ∀ x ∈ coreTensorPower D d w h n,
    (legBead h a b : RootPower D.a d n) * x * ↑(legBead h a b)⁻¹ ∈ coreTensorPower D d w h n ∧
      (↑(legBead h a b)⁻¹ : RootPower D.a d n) * x * legBead h a b ∈ coreTensorPower D d w h n)

include hconj in
theorem conj_bead₁_mem (a b : Fin N) (e : Bool) {x : RootPower D.a d N}
    (hx : x ∈ coreTensorPower D d w h N) :
    (bead₁ h a b e : RootPower D.a d N) * x * ↑(bead₁ h a b e)⁻¹ ∈ coreTensorPower D d w h N ∧
      (↑(bead₁ h a b e)⁻¹ : RootPower D.a d N) * x * bead₁ h a b e ∈
        coreTensorPower D d w h N := by
  cases e
  · simpa [bead₁, and_comm] using hconj N b a x hx
  · simpa [bead₁] using hconj N a b x hx

variable (hmerge : ∀ {a b : Fin 4}, a ≠ b → ∀ x ∈ coreTensorPower D d w h 4,
    rootMerge D.a d a b x ∈ coreTensorPower D d w h 4)
  (hthree : ∀ e e' : Bool, ((bead₁ h 0 1 e * bead₁ h 0 2 e' * (bead₁ h 0 1 e)⁻¹ *
    (bead₁ h 0 2 e')⁻¹ : (RootPower D.a d 3)ˣ) : RootPower D.a d 3) ∈ coreTensorPower D d w h 3)

include h1 hmul hthree in
/-- Two beads seen from the one leg that they share have their commutator in the core. -/
theorem commutator_bead₁_mem_of_ne {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (e e' : Bool) :
    ((bead₁ h a b e * bead₁ h a c e' * (bead₁ h a b e)⁻¹ * (bead₁ h a c e')⁻¹ :
      (RootPower D.a d N)ˣ) : RootPower D.a d N) ∈ coreTensorPower D d w h N := by
  let σ : Fin 3 ↪ Fin N :=
    ⟨![a, b, c], fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]⟩
  have := h.rootPlace_mem h1 hmul σ (hthree e e')
  have e₀ : ∀ v : (RootPower D.a d 3)ˣ, rootPlace D.a d σ (v : RootPower D.a d 3) =
      (Units.map (rootPlace D.a d σ).toMonoidHom v : (RootPower D.a d N)ˣ) := fun _ ↦ rfl
  rw [e₀, map_mul, map_mul, map_mul, map_inv, map_inv, map_rootPlace_bead₁,
    map_rootPlace_bead₁] at this
  exact this

include h1 hmul hconj hmerge hthree in
/-- Two beads on the same pair of legs seen from one of them have their commutator in the core. -/
theorem commutator_bead₁_mem (e e' : Bool) :
    ((bead₁ h 0 1 e * bead₁ h 0 1 e' * (bead₁ h 0 1 e)⁻¹ * (bead₁ h 0 1 e')⁻¹ :
      (RootPower D.a d 2)ˣ) : RootPower D.a d 2) ∈ coreTensorPower D d w h 2 := by
  -- three legs, seen from either leg
  have hfirst : ∀ {a b c : Fin 4}, a ≠ b → a ≠ c → b ≠ c → ∀ f f' : Bool,
      ((bead₁ h a c f' * (bead₁ h a b f)⁻¹ * (bead₁ h a c f')⁻¹ * bead₁ h a b f :
        (RootPower D.a d 4)ˣ) : RootPower D.a d 4) ∈ coreTensorPower D d w h 4 := by
    intro a b c hab hac hbc f f'
    have := (conj_bead₁_mem h hconj a b f
      (commutator_bead₁_mem_of_ne h h1 hmul hthree hab hac hbc f f')).2
    simpa [mul_assoc] using this
  have hsecond : ∀ {a b c : Fin 4}, a ≠ b → a ≠ c → b ≠ c → ∀ f f' : Bool,
      ((bead₁ h c b f' * (bead₁ h a b f)⁻¹ * (bead₁ h c b f')⁻¹ * bead₁ h a b f :
        (RootPower D.a d 4)ˣ) : RootPower D.a d 4) ∈ coreTensorPower D d w h 4 := by
    intro a b c hab hac hbc f f'
    have := (conj_bead₁_mem h hconj b c (!f')
      (commutator_bead₁_mem_of_ne h h1 hmul hthree hab.symm hbc hac (!f) (!f'))).2
    rw [bead₁_swap h b c f', bead₁_swap h b a f]
    simpa [mul_assoc] using this
  set A := bead₁ h (0 : Fin 4) 2 e' with hA
  set B := bead₁ h (3 : Fin 4) 1 e' with hB
  set P := bead₁ h (0 : Fin 4) 1 e with hP
  set P' := bead₁ h (0 : Fin 4) 2 e with hP'
  have hAP := hfirst (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) e e'
  have hBP := hsecond (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide) e e'
  rw [← hA, ← hP] at hAP
  rw [← hB, ← hP] at hBP
  set G : RootPower D.a d 4 := ↑(A * B * P⁻¹ * B⁻¹ * A⁻¹ * P) with hG_def
  have hG : G ∈ coreTensorPower D d w h 4 := by
    have := h.mul_mem_coreTensorPower hmul (conj_bead₁_mem h hconj 0 2 e' hBP).1 hAP
    rw [← hA] at this
    simpa [hG_def, mul_assoc] using this
  have hP'm : (↑P'⁻¹ : RootPower D.a d 4) ∈ legSupp D.a d {0, 2} := (bead₁_mem h 0 2 e).2
  have hPm : (↑P⁻¹ : RootPower D.a d 4) ∈ legSupp D.a d {0, 1} := (bead₁_mem h 0 1 e).2
  have hmove := merge_merge_conj h (p := (0 : Fin 4)) (q := 1) (r := 2) (s := 3) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) e'
    (↑(bead₁ h (0 : Fin 2) 1 e)⁻¹ : RootPower D.a d 2)
  have hplace : ∀ {b : Fin 4} (h0b : (0 : Fin 4) ≠ b),
      rootPlace D.a d (pairLeg h0b) (↑(bead₁ h (0 : Fin 2) 1 e)⁻¹ : RootPower D.a d 2) =
        ↑(bead₁ h 0 b e)⁻¹ := fun h0b ↦ by
    have := map_inv (Units.map (rootPlace D.a d (pairLeg h0b)).toMonoidHom) (bead₁ h 0 1 e)
    rw [map_rootPlace_bead₁, pairLeg_zero, pairLeg_one] at this
    exact congrArg Units.val this
  rw [hplace, hplace, ← hA, ← hB, ← hP, ← hP'] at hmove
  rw [show (A : RootPower D.a d 4) * B * ↑P⁻¹ * ↑B⁻¹ * ↑A⁻¹ = G * ↑P⁻¹ by
    simp [hG_def, mul_assoc]] at hmove
  rw [rootMerge_mul_right _ (by decide) hPm (by decide),
    (rootMerge_bead₁ h (a := 2) (b := 1) (by decide) (p := 0) (q := 1) (by decide) (by decide)
      (by decide) e).2, if_neg (by decide), if_pos rfl, ← hP'] at hmove
  set G₁ := rootMerge D.a d (2 : Fin 4) 1 G
  have hG₁ : G₁ ∈ coreTensorPower D d w h 4 := hmerge (by decide) _ hG
  rw [show G₁ * (↑P'⁻¹ : RootPower D.a d 4) = ↑P'⁻¹ * (↑P' * G₁ * ↑P'⁻¹) by
      simp [mul_assoc], rootMerge_mul_left _ (by decide) hP'm (by decide)] at hmove
  have hG₂ : rootMerge D.a d (0 : Fin 4) 3 (↑P' * G₁ * ↑P'⁻¹) ∈ coreTensorPower D d w h 4 :=
    hmerge (by decide) _ (conj_bead₁_mem h hconj 0 2 e hG₁).1
  refine (h.rootPlace_mem_iff h1 hmul (pairLeg (show (0 : Fin 4) ≠ 2 by decide))).1 ?_
  have e₀ : ∀ v : (RootPower D.a d 2)ˣ,
      rootPlace D.a d (pairLeg (show (0 : Fin 4) ≠ 2 by decide)) (v : RootPower D.a d 2) =
        (Units.map (rootPlace D.a d (pairLeg (show (0 : Fin 4) ≠ 2 by decide))).toMonoidHom v :
          (RootPower D.a d 4)ˣ) := fun _ ↦ rfl
  rw [e₀, map_mul, map_mul, map_mul, map_inv, map_inv, map_rootPlace_bead₁, map_rootPlace_bead₁,
    pairLeg_zero, pairLeg_one, ← hA, ← hP']
  rw [← Units.mul_inv_cancel_left P' (rootMerge D.a d (0 : Fin 4) 3 _), hmove] at hG₂
  simpa [mul_assoc] using hG₂

end Canon.FormalQuantumGroup

end
