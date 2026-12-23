/-
Cohomology modulo two of a cover whose group is the Klein four group.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Klein.Twist
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Classes of a cover with the Klein four group

For universal labels and sheets on which a point has a stabiliser of the four elements of two
commuting involutions, the first cohomology of the cover has dimension at most two, and the
second at least three: the classes of the central extensions of the stabiliser by two elements.

## Main results

* `NormalSurfaces.Haken.Klein.finrank_ker_coboundary_one_le`.
* `NormalSurfaces.Haken.Klein.finrank_range_add_three_le`.

This file contains lemmas and auxiliary definitions only.
-/

open Finset Module

namespace NormalSurfaces.Haken.Klein

variable {ι : Type} [LinearOrder ι] {P : Type} [Group P] {S : Type} [MulAction P S]
  {tets : Finset (Finset ι)} {ℓ : ι → ι → P}

/-- The value of a cochain at a set of vertices and a sheet, as a functional. -/
def readAt (tets : Finset (Finset ι)) (k : ℕ) (σ : Finset ι) (s : S) :
    Cochain tets k S →ₗ[ZMod 2] ZMod 2 where
  toFun d := d.read σ s
  map_add' d d' := by unfold Cochain.read; split_ifs <;> simp
  map_smul' r d := by unfold Cochain.read; split_ifs <;> simp

/-- A part of a tetrahedron with three vertices is a triangle. -/
theorem triple_mem_cells {t : Finset ι} (ht : t ∈ tets) {u v w : ι} (hu : u ∈ t) (hv : v ∈ t)
    (hw : w ∈ t) (huv : u < v) (hvw : v < w) : {u, v, w} ∈ cells tets 2 :=
  mem_cells.2 ⟨t, ht, by simp [insert_subset_iff, hu, hv, hw], by
    rw [card_insert_of_notMem (by simp [huv.ne, (huv.trans hvw).ne]), card_pair hvw.ne]⟩

/-- Shifted labels project to the labels. -/
theorem pointHom_oriented {W : Type} [AddCommGroup W] {ω : P → P → S → W} {hω : IsTwist ω}
    (hℓ : IsLabel tets ℓ) (e : ι → ι → S → W) :
    ∀ t ∈ tets, ∀ u ∈ t, ∀ v ∈ t,
      Twisted.pointHom (oriented (fun u v => (⟨ℓ u v, e u v⟩ : Twisted hω)) u v) = ℓ u v := by
  intro t ht u hu v hv
  unfold oriented
  split_ifs with h₁ h₂
  · rfl
  · rw [map_inv]
    exact inv_eq_of_mul_eq_one_left ((hℓ t ht u hu v hv u hu).trans (hℓ.self ht hu))
  · obtain rfl : u = v := le_antisymm (not_lt.1 h₂) (not_lt.1 h₁)
    rw [map_one, hℓ.self ht hu]

/-- A set of four is an increasing quadruple. -/
theorem exists_sorted_quad {σ : Finset ι} (h : σ.card = 4) :
    ∃ u v w z, u < v ∧ v < w ∧ w < z ∧ σ = {u, v, w, z} := by
  refine ⟨_, _, _, _, (σ.orderEmbOfFin h).strictMono (show (0 : Fin 4) < 1 by decide),
    (σ.orderEmbOfFin h).strictMono (show (1 : Fin 4) < 2 by decide),
    (σ.orderEmbOfFin h).strictMono (show (2 : Fin 4) < 3 by decide), ?_⟩
  conv_lhs => rw [← image_orderEmbOfFin_univ σ h,
    show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [image_insert]

/-- The coboundary on a tetrahedron. -/
theorem coboundary_quad (hℓ : IsLabel tets ℓ) (d : Cochain tets 2 S) {u v w z : ι} (huv : u < v)
    (hvw : v < w) (hwz : w < z) (hσ : {u, v, w, z} ∈ cells tets 3) (s : S) :
    coboundary tets ℓ 2 d (⟨{u, v, w, z}, hσ⟩, s) =
      d.read {v, w, z} s + d.read {u, w, z} s + d.read {u, v, z} s +
        d.read {u, v, w} (ℓ w z • s) := by
  obtain ⟨t, ht, hσt, -⟩ := mem_cells.1 hσ
  have huw := huv.trans hvw
  have hvz := hvw.trans hwz
  have huz := huw.trans hwz
  rw [coboundary_apply, sum_insert (by simp [huv.ne, huw.ne, huz.ne]),
    sum_insert (by simp [hvw.ne, hvz.ne]), sum_pair hwz.ne]
  have e1 : ({u, v, w, z} : Finset ι).erase u = {v, w, z} := by ext x; simp; grind
  have e2 : ({u, v, w, z} : Finset ι).erase v = {u, w, z} := by ext x; simp; grind
  have e3 : ({u, v, w, z} : Finset ι).erase w = {u, v, z} := by ext x; simp; grind
  have e4 : ({u, v, w, z} : Finset ι).erase z = {u, v, w} := by ext x; simp; grind
  simp only [e1, e2, e3, e4]
  rw [sheetShift_eq ℓ (a := z) (b := z) (by simp) (by simp [hvz.le, hwz.le]) (by simp)
      (by simp [huz.le, hvz.le, hwz.le]),
    sheetShift_eq ℓ (a := z) (b := z) (by simp) (by simp [huz.le, hwz.le]) (by simp)
      (by simp [huz.le, hvz.le, hwz.le]),
    sheetShift_eq ℓ (a := z) (b := z) (by simp) (by simp [huz.le, hvz.le]) (by simp)
      (by simp [huz.le, hvz.le, hwz.le]),
    sheetShift_eq ℓ (a := w) (b := z) (by simp) (by simp [huw.le, hvw.le]) (by simp)
      (by simp [huz.le, hvz.le, hwz.le]),
    hℓ.self ht (hσt (by simp)), one_smul]
  ac_rfl

/-- A subspace and an injective map that meets it in zero add their dimensions. -/
theorem finrank_add_le_of_disjoint {V M : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup M] [Module (ZMod 2) M] [FiniteDimensional (ZMod 2) M]
    {A K : Submodule (ZMod 2) M} {Γ : V →ₗ[ZMod 2] M} (hA : A ≤ K)
    (hΓK : LinearMap.range Γ ≤ K) (hΓ : ∀ c, Γ c ∈ A → c = 0) :
    finrank (ZMod 2) A + finrank (ZMod 2) V ≤ finrank (ZMod 2) K := by
  have hinj : Function.Injective Γ := (injective_iff_map_eq_zero Γ).2 fun c hc =>
    hΓ c (hc ▸ Submodule.zero_mem _)
  have hdisj : A ⊓ LinearMap.range Γ = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    obtain ⟨c, rfl⟩ := hx.2
    rw [hΓ c hx.1, map_zero]
  have h := Submodule.finrank_sup_add_finrank_inf_eq A (LinearMap.range Γ)
  rw [hdisj, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hinj] at h
  exact h ▸ Submodule.finrank_mono (sup_le hA hΓK)

variable [Finite S]

/-- **The first cohomology has dimension at most two** when the stabiliser of a sheet has at
most four elements. -/
theorem finrank_ker_coboundary_one_le (hℓ : IsLabel tets ℓ) (hu : HasUniversalLabels tets ℓ)
    (y₀ : S) (htrans : ∀ y : S, ∃ p : P, p • y₀ = y) {a b : P} (hb : b • y₀ = y₀)
    (hstab : ∀ f : P, f • y₀ = y₀ → f = 1 ∨ f = a ∨ f = b ∨ f = a * b) :
    finrank (ZMod 2) (LinearMap.ker (coboundary (S := S) tets ℓ 1)) ≤
      finrank (ZMod 2) (LinearMap.range (coboundary (S := S) tets ℓ 0)) + 2 := by
  classical
  set K := LinearMap.ker (coboundary (S := S) tets ℓ 1)
  have hω : IsTwist fun (_ _ : P) (_ : S) => (0 : K →ₗ[ZMod 2] ZMod 2) :=
    ⟨fun w => LinearMap.ext fun c => CharTwo.add_self_eq_zero (w c), fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ _ _ => rfl⟩
  let e : ι → ι → S → K →ₗ[ZMod 2] ZMod 2 := fun u v y => (readAt tets 1 {u, v} y).comp K.subtype
  have hM : IsLabel tets (oriented fun u v => (⟨ℓ u v, e u v⟩ : Twisted hω)) := by
    refine isLabel_oriented fun t ht u hu v hv w hw huv hvw => ?_
    refine Twisted.ext (hℓ t ht u hu v hv w hw) (funext fun y => LinearMap.ext fun c => ?_)
    have h := congrFun (LinearMap.mem_ker.1 c.2) (⟨_, triple_mem_cells ht hu hv hw huv hvw⟩, y)
    rw [coboundary_triple hℓ _ huv hvw, Pi.zero_apply, CharTwo.add_eq_zero] at h
    simpa [e, readAt] using h
  obtain ⟨Φ, κ, hκ, hπ⟩ := hu _ _ hM
  have hpt : ∀ p, (Φ p).point = p := hπ Twisted.pointHom (pointHom_oriented hℓ e)
  let ν : K →ₗ[ZMod 2] ZMod 2 × ZMod 2 := ((Φ a).shift y₀).prod ((Φ b).shift y₀)
  suffices hker : LinearMap.ker ν ≤
      Submodule.comap K.subtype (LinearMap.range (coboundary (S := S) tets ℓ 0)) by
    have h₁ := Submodule.finrank_mono hker
    have h₂ : finrank (ZMod 2) (Submodule.comap K.subtype
        (LinearMap.range (coboundary (S := S) tets ℓ 0))) ≤
        finrank (ZMod 2) (LinearMap.range (coboundary (S := S) tets ℓ 0)) :=
      LinearMap.finrank_le_finrank_of_injective
        (f := (K.subtype.domRestrict _).codRestrict _ fun c => c.2)
        fun c d h => Subtype.ext (Subtype.ext (congrArg
          (fun e : LinearMap.range (coboundary (S := S) tets ℓ 0) => e.1) h :))
    have h₃ := LinearMap.finrank_range_add_finrank_ker ν
    have h₄ := Submodule.finrank_le (LinearMap.range ν)
    rw [Module.finrank_prod, Module.finrank_self] at h₄
    omega
  intro c hc
  replace hc : (Φ a).shift y₀ c = 0 ∧ (Φ b).shift y₀ c = 0 :=
    Prod.mk_eq_zero.1 (LinearMap.mem_ker.1 hc)
  have hcross : ∀ p q y, (Φ (p * q)).shift y c = (Φ p).shift (q • y) c + (Φ q).shift y c :=
    fun p q y => by simp [map_mul, hpt]
  choose r hr using htrans
  let γ : S → ZMod 2 := fun y => (Φ (r y)).shift y₀ c
  have hzero : ∀ f : P, f • y₀ = y₀ → (Φ f).shift y₀ c = 0 := fun f hf => by
    rcases hstab f hf with rfl | rfl | rfl | rfl
    · simp
    · exact hc.1
    · exact hc.2
    · rw [hcross, hb, hc.1, hc.2, add_zero]
  have hD : ∀ p y, (Φ p).shift y c = γ (p • y) + γ y := fun p y => by
    set f := (r (p • y))⁻¹ * p * r y
    have hf : f • y₀ = y₀ := by
      rw [mul_smul, mul_smul, hr, inv_smul_eq_iff, hr]
    have h₁ := hcross (r (p • y)) f y₀
    rw [hf, hzero f hf, add_zero, show r (p • y) * f = p * r y by simp [f, ← mul_assoc],
      hcross, hr] at h₁
    change (Φ p).shift y c + γ y = γ (p • y) at h₁
    rw [← h₁, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  let f' : ι → S → ZMod 2 := fun u y => (κ u).shift y c + γ ((κ u).point • y)
  let f₀ : Cochain tets 0 S := fun q => if h : q.1.1.Nonempty then f' (q.1.1.max' h) q.2 else 0
  refine ⟨f₀, funext fun ⟨⟨σ, hσ⟩, y⟩ => ?_⟩
  obtain ⟨t, ht, hσt, hcard⟩ := mem_cells.1 hσ
  obtain ⟨u, v, huv, rfl⟩ : ∃ u v, u < v ∧ σ = {u, v} := by
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hcard
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, rfl⟩
    · exact ⟨v, u, h, pair_comm u v⟩
  have hu' : u ∈ t := hσt (by simp)
  have hv' : v ∈ t := hσt (by simp)
  have hone : ∀ {z}, z ∈ t → ∀ y', f₀.read {z} y' = f' z y' := fun {z} hz y' => by
    rw [Cochain.read, dif_pos (mem_cells.2 ⟨t, ht, by simpa using hz, rfl⟩)]
    simp [f₀]
  rw [coboundary_pair hℓ _ huv, hone hu', hone hv']
  have hN := hκ t ht u hu' v hv'
  rw [oriented, if_pos huv] at hN
  have hp : ℓ u v = (κ u).point⁻¹ * ℓ u v * (κ v).point := by
    simpa [hpt] using congrArg Twisted.point hN
  have hs : (c : Cochain tets 1 S).read {u, v} y =
      ((κ u)⁻¹ * Φ (ℓ u v) * κ v).shift y c :=
    LinearMap.congr_fun (congrFun (congrArg Twisted.shift hN) y) c
  rw [Submodule.coe_subtype, ← Cochain.read_eq (c : Cochain tets 1 S) ⟨{u, v}, hσ⟩, hs]
  simp only [Twisted.shift_mul, Twisted.shift_inv, hpt,
    LinearMap.add_apply, add_zero, hD, smul_smul]
  have hp' : (κ u).point * ℓ u v = ℓ u v * (κ v).point := by
    conv_lhs => rw [hp]
    simp [← mul_assoc]
  rw [← mul_assoc, ← hp, ← hp']
  simp only [f', smul_smul]
  abel

/-- The bilinear forms of the classes of the extensions. -/
def classForm (c : Fin 3 → ZMod 2) (v w : ZMod 2 × ZMod 2) : ZMod 2 :=
  c 0 * v.1 * w.1 + c 1 * v.2 * w.2 + c 2 * v.1 * w.2

/-- **The second cohomology has dimension at least three** when the stabiliser of a sheet is the
Klein four group. -/
theorem finrank_range_add_three_le (hℓ : IsLabel tets ℓ) (hu : HasUniversalLabels tets ℓ)
    (y₀ : S) (htrans : ∀ y : S, ∃ p : P, p • y₀ = y) {j : ZMod 2 × ZMod 2 → P}
    (hj : ∀ x x', j (x + x') = j x * j x') (hinj : Function.Injective j)
    (hstab : ∀ f : P, f • y₀ = y₀ ↔ ∃ x, j x = f) :
    finrank (ZMod 2) (LinearMap.range (coboundary (S := S) tets ℓ 1)) + 3 ≤
      finrank (ZMod 2) (LinearMap.ker (coboundary (S := S) tets ℓ 2)) := by
  classical
  choose r hr using htrans
  let η : P → S → ZMod 2 × ZMod 2 := fun p y => Function.invFun j ((r (p • y))⁻¹ * p * r y)
  have hη : ∀ p y, j (η p y) = (r (p • y))⁻¹ * p * r y := fun p y =>
    Function.invFun_eq ((hstab _).1 (by rw [mul_smul, mul_smul, hr, inv_smul_eq_iff, hr]))
  have hj0 : j 0 = 1 := mul_eq_left.1 ((hj 0 0).symm.trans (congrArg j (add_zero 0)))
  have hη1 : ∀ y, η 1 y = 0 := fun y => hinj (by simp [hη, hj0])
  have hηm : ∀ p q y, η (p * q) y = η p (q • y) + η q y := fun p q y =>
    hinj (by simp [hη, hj, mul_smul, mul_assoc])
  let ω : (Fin 3 → ZMod 2) → P → P → S → ZMod 2 := fun c p q y =>
    classForm c (η p (q • y)) (η q y)
  have hω : ∀ c, IsTwist (ω c) := fun c =>
    ⟨CharTwo.add_self_eq_zero, fun q y => by simp [ω, classForm, hη1],
      fun p y => by simp [ω, classForm, hη1], fun p q r y => by
        simp only [ω, classForm, hηm, mul_smul, Prod.fst_add, Prod.snd_add]
        ring⟩
  let u₃ : {σ // σ ∈ cells tets 2} → Fin 3 → ι := fun σ =>
    σ.1.orderEmbOfFin (by obtain ⟨_, -, -, h⟩ := mem_cells.1 σ.2; exact h)
  let Γ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] Cochain tets 2 S :=
    { toFun := fun c q => ω c (ℓ (u₃ q.1 0) (u₃ q.1 1)) (ℓ (u₃ q.1 1) (u₃ q.1 2)) q.2
      map_add' := fun c c' => by ext q; simp only [ω, classForm, Pi.add_apply]; ring
      map_smul' := fun s c => by
        ext q; simp only [ω, classForm, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hΓ : ∀ c {u v w : ι}, u < v → v < w → ∀ (h : {u, v, w} ∈ cells tets 2) (y : S),
      Γ c (⟨_, h⟩, y) = ω c (ℓ u v) (ℓ v w) y := fun c {u v w} huv hvw h y => by
    have e : ![u, v, w] = u₃ ⟨_, h⟩ := by
      refine orderEmbOfFin_unique _ (fun i => by fin_cases i <;> simp) ?_
      intro i i' hii'
      have huw := huv.trans hvw
      fin_cases i <;> fin_cases i' <;> simp_all
    simp [Γ, ← e]
  have hle : LinearMap.range (coboundary (S := S) tets ℓ 1) ⊔ LinearMap.range Γ ≤
      LinearMap.ker (coboundary (S := S) tets ℓ 2) := by
    refine sup_le ?_ ?_
    · rintro _ ⟨d, rfl⟩
      exact LinearMap.mem_ker.2 (coboundary_coboundary hℓ d)
    rintro _ ⟨c, rfl⟩
    ext ⟨⟨σ, hσ⟩, s⟩
    obtain ⟨t, ht, hσt, hcard⟩ := mem_cells.1 hσ
    obtain ⟨u, v, w, z, huv, hvw, hwz, rfl⟩ := exists_sorted_quad hcard
    have hu' : u ∈ t := hσt (by simp)
    have hv' : v ∈ t := hσt (by simp)
    have hw' : w ∈ t := hσt (by simp)
    have hz' : z ∈ t := hσt (by simp)
    rw [coboundary_quad hℓ _ huv hvw hwz, Pi.zero_apply]
    simp only [Cochain.read, dif_pos (triple_mem_cells ht hv' hw' hz' hvw hwz),
      dif_pos (triple_mem_cells ht hu' hw' hz' (huv.trans hvw) hwz),
      dif_pos (triple_mem_cells ht hu' hv' hz' huv (hvw.trans hwz)),
      dif_pos (triple_mem_cells ht hu' hv' hw' huv hvw),
      hΓ c hvw hwz, hΓ c (huv.trans hvw) hwz, hΓ c huv (hvw.trans hwz), hΓ c huv hvw]
    have e := (hω c).cocycle (ℓ u v) (ℓ v w) (ℓ w z) s
    rw [hℓ t ht u hu' v hv' w hw', hℓ t ht v hv' w hw' z hz'] at e
    rw [← CharTwo.add_eq_zero.2 e]
    abel
  have hinjΓ : ∀ c, Γ c ∈ LinearMap.range (coboundary (S := S) tets ℓ 1) → c = 0 := by
    rintro c ⟨d, hd⟩
    have hM : IsLabel tets
        (oriented fun u v => (⟨ℓ u v, fun y => d.read {u, v} y⟩ : Twisted (hω c))) := by
      refine isLabel_oriented fun t ht u hu v hv w hw huv hvw => ?_
      refine Twisted.ext (hℓ t ht u hu v hv w hw) (funext fun y => ?_)
      have h := congrFun hd (⟨_, triple_mem_cells ht hu hv hw huv hvw⟩, y)
      rw [coboundary_triple hℓ _ huv hvw, hΓ c huv hvw] at h
      rw [Twisted.shift_mul, ← h]
      calc _ = (d.read {u, v} (ℓ v w • y) + d.read {u, v} (ℓ v w • y)) +
            (d.read {v, w} y + d.read {v, w} y) + d.read {u, w} y := by abel
        _ = _ := by simp [CharTwo.add_self_eq_zero]
    obtain ⟨Φ, κ, -, hπ⟩ := hu _ _ hM
    have hpt : ∀ p, (Φ p).point = p :=
      hπ Twisted.pointHom (pointHom_oriented hℓ fun u v y => d.read {u, v} y)
    have hq : ∀ x, classForm c x x = 0 := fun x => by
      have hfix : j x • y₀ = y₀ := (hstab _).2 ⟨x, rfl⟩
      have hηx : η (j x) y₀ = x := hinj (by
        obtain ⟨x₀, hx₀⟩ := (hstab (r y₀)).1 (hr y₀)
        rw [hη, hfix, ← hx₀, mul_assoc, ← hj, add_comm, hj, inv_mul_cancel_left])
      have hsq : j x * j x = 1 := by rw [← hj, ← hj0]; exact congrArg j (CharTwo.add_self_eq_zero x)
      have h := congrFun (congrArg Twisted.shift (congrArg Φ hsq)) y₀
      rw [map_mul, map_one, Twisted.shift_mul, Twisted.shift_one, hpt, hfix,
        CharTwo.add_self_eq_zero, zero_add] at h
      simpa [ω, hfix, hηx] using h
    have h10 := hq (1, 0)
    have h01 := hq (0, 1)
    have h11 := hq (1, 1)
    simp only [classForm, mul_one, mul_zero, add_zero, zero_add] at h10 h01 h11
    rw [h10, h01, zero_add, zero_add] at h11
    funext i
    fin_cases i <;> assumption
  have h := finrank_add_le_of_disjoint (le_trans le_sup_left hle) (le_trans le_sup_right hle) hinjΓ
  rwa [Module.finrank_fin_fun] at h

end NormalSurfaces.Haken.Klein
