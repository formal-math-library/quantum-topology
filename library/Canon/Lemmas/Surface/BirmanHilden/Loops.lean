/-
The fundamental group of the marked sphere minus its marked points.
-/
import Canon.Lemmas.Braid.InvolutionFaithful
import Canon.Lemmas.Braid.PageTwist
import Canon.Lemmas.Surface.BirmanHilden.Sphere

/-!
# Loops of the marked sphere

The complement of `0, …, n - 1` and `∞` in the sphere has a free fundamental group; the meridians
at the marked points are conjugate to the generators and to the inverse of their product, and the
maps of braid words act by Artin's automorphisms.

## Main definitions

* `Surface.BirmanHilden.Compl n`: the complement; `Surface.BirmanHilden.basePoint n`.
* `Surface.BirmanHilden.toInvolutions n`: the projection of the free group to the free product
  of groups of order two on the natural numbers.

## Main results

* `Surface.BirmanHilden.exists_freeBasis`.
-/

open OnePoint Set Topology unitInterval MulOpposite
open Braid.Straighten InvolutionProduct

noncomputable section

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism induces a bijection of fundamental groups. -/
theorem bijective_mapOfEq_homeomorph (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    Function.Bijective (mapOfEq (e : C(X, Y)) h) := by
  subst h
  have : mapOfEq (e : C(X, Y)) (rfl : e x = e x) = map (e : C(X, Y)) x := by
    ext g
    rw [mapOfEq_apply, map_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [this]
  exact map_homeomorph_bijective e x

end FundamentalGroup

namespace Surface.BirmanHilden

variable {n : ℕ}

/-- The complement of the marked points in the sphere. -/
abbrev Compl (n : ℕ) : Type := ↥(branchSet n)ᶜ

/-- The base point of the complement: the base point of the page. -/
def basePoint (n : ℕ) : Compl n := (planePage n).symm ⟨base n, base_mem_page n⟩

/-- The base point is the point of the plane. -/
theorem coe_basePoint (n : ℕ) : (basePoint n : OnePoint ℂ) = ((base n : ℂ) : OnePoint ℂ) := by
  show (((⟨unsqueeze _ (base n).re, (base n).im⟩ : ℂ)) : OnePoint ℂ) = _
  rw [unsqueeze, if_pos (by simp [base])]

/-- The projection of the free group on `n` letters to the free product of groups of order two
on the natural numbers. -/
def toInvolutions (n : ℕ) : FreeGroup (Fin n) →* InvolutionProduct ℕ :=
  (fold (α := ℕ)).comp (FreeGroup.map Fin.val)

/-- The projection on a generator. -/
@[simp]
theorem toInvolutions_of (k : Fin n) : toInvolutions n (FreeGroup.of k) = gen k.val := by
  simp [toInvolutions]

/-- The Artin substitution descends along the projection. -/
theorem toInvolutions_artinHom {p q : Fin n} (hpq : p ≠ q) (g : FreeGroup (Fin n)) :
    toInvolutions n (FreeGroup.artinHom p q g) =
      InvolutionProduct.twist p.val q.val (toInvolutions n g) := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom
    ((toInvolutions n).comp (FreeGroup.artinHom p q))
    ((InvolutionProduct.twist p.val q.val).comp (toInvolutions n)) fun c => ?_) g
  by_cases hp : c = p
  · subst hp; simp
  · by_cases hq : c = q
    · subst hq
      simp [twist_right (Fin.val_injective.ne hpq), FreeGroup.artinHom_of_right hpq]
    · simp [twist_of_ne (Fin.val_injective.ne hp) (Fin.val_injective.ne hq),
        FreeGroup.artinHom_of_ne hp hq]

/-- The page maps of a word act on the classes of loops by the automorphism of the word. -/
theorem map_loopClass_wordMap {ψ : FundamentalGroup ↥(page n) ⟨base n, base_mem_page n⟩ ≃*
      FreeGroup (Fin n)}
    (hA : ∀ (a : Fin (n - 1) × Bool) (l : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n)
        (hl' : ∀ t, pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l t ∈
          page n),
      ψ (VanKampen.loopClass (base_mem_page n)
          (pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l) hl') =
        Braid.artinLetterEquiv a (ψ (VanKampen.loopClass (base_mem_page n) l hl)))
    (w : List (Fin (n - 1) × Bool)) (l l' : Path (base n) (base n)) (hl : ∀ t, l t ∈ page n)
    (hl' : ∀ t, l' t ∈ page n) (h : ∀ t, l' t = wordMap w w.length (l t)) :
    ψ (VanKampen.loopClass (base_mem_page n) l' hl') =
      Braid.artinWordEquiv w (ψ (VanKampen.loopClass (base_mem_page n) l hl)) := by
  induction w generalizing l with
  | nil =>
    obtain rfl : l' = l := Path.ext (funext fun t => (h t).trans (wordMap_nil _ _))
    rfl
  | cons a w ih =>
    have hl₁ : ∀ t, pushLoop (letterMap a 1) (continuous_letterMap a 1) (letterMap_base a 1) l t ∈
        page n := fun t => (letterMap_mem_page_iff a _).2 (hl t)
    rw [ih _ hl₁ (fun t => (h t).trans (wordMap_cons_length a w _)), hA a l hl hl₁,
      Braid.artinWordEquiv_cons]

/-- **A free basis of the group of the complement.** -/
theorem exists_freeBasis (hn : 1 ≤ n) :
    ∃ φ : FundamentalGroup (Compl n) (basePoint n) ≃* FreeGroup (Fin n),
      (∀ (k : Fin n) {q : Compl n} (μ : Path q q) (γ : Path q (basePoint n)),
        (∀ t, (μ t : OnePoint ℂ) = ((slotCircle k.val (1 / 8) t : ℂ) : OnePoint ℂ)) →
          IsConj (φ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)))) (FreeGroup.of k)) ∧
      (∀ {q : Compl n} (μ : Path q q) (γ : Path q (basePoint n)),
        (∀ t, (μ t : OnePoint ℂ) = (((rimCircle n).symm t : ℂ) : OnePoint ℂ)) →
          IsConj (φ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))))
            (List.ofFn FreeGroup.of).prod⁻¹) ∧
      ∀ (w : List (Fin (n - 1) × Bool)) (h : C(Compl n, Compl n)),
        (∀ (z : ℂ) (hz : (z : OnePoint ℂ) ∈ (branchSet n)ᶜ),
          (h ⟨z, hz⟩ : OnePoint ℂ) = ((wordMap w w.length z : ℂ) : OnePoint ℂ)) →
          ∀ (hb : h (basePoint n) = basePoint n) (g : FundamentalGroup (Compl n) (basePoint n)),
          φ (FundamentalGroup.mapOfEq h hb g) = Braid.artinWordEquiv w (φ g) := by
  obtain ⟨ψ, Ψ, hM, hH, hC, hS, hL, hA⟩ := exists_page_cocycle_artin n
  set e := planePage n
  have he : e (basePoint n) = ⟨base n, base_mem_page n⟩ := e.apply_symm_apply _
  let φ := (MulEquiv.ofBijective _ (FundamentalGroup.bijective_mapOfEq_homeomorph e he)).trans ψ
  -- the value of the class of a loop of the complement
  have hφ : ∀ (p : Path (basePoint n) (basePoint n)) (l : Path (base n) (base n))
      (hl : ∀ t, l t ∈ page n), (∀ t, (e (p t) : ℂ) = l t) →
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
        ψ (VanKampen.loopClass (base_mem_page n) l hl) := by
    intro p l hl hpl
    show ψ (FundamentalGroup.mapOfEq (e : C(Compl n, page n)) he _) = _
    rw [FundamentalGroup.mapOfEq_apply]
    refine congrArg (fun q => ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) ?_
      (a₁ := (p.map e.continuous).cast he.symm he.symm) (a₂ := l.subtypeMk hl)
    exact Path.ext (funext fun t => Subtype.ext (hpl t))
  -- a loop of the page, carried to the base point, is conjugate to its value
  have hcarry : ∀ {z : ℂ} (μ₀ : Path z z), (∀ t, μ₀ t ∈ page n) →
      (∀ t, (μ₀ t).re ≤ (n : ℝ) - 1 / 4) → ∀ {q : Compl n} (μ : Path q q)
      (γ : Path q (basePoint n)), (∀ t, (μ t : OnePoint ℂ) = ((μ₀ t : ℂ) : OnePoint ℂ)) →
      IsConj (φ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)))) (Ψ _ _ μ₀).unop := by
    intro z μ₀ hμ₀ hre q μ γ hμ
    have hval : ∀ t, (e (μ t) : ℂ) = μ₀ t := fun t => by
      have hz : ((μ₀ t : ℂ) : OnePoint ℂ) ∈ (branchSet n)ᶜ := hμ t ▸ (μ t).2
      rw [show μ t = ⟨_, hz⟩ from Subtype.ext (hμ t)]
      exact planePage_coe hz (hre t)
    have hq : (e q : ℂ) = z := by simpa using hval 0
    let γ' : Path z (base n) := (γ.map (continuous_subtype_val.comp e.continuous)).cast hq.symm
      (congrArg Subtype.val he).symm
    have hγ : ∀ t, γ' t ∈ page n := fun t => (e (γ t)).2
    have hγs : ∀ t, γ'.symm t ∈ page n := fun t => hγ (σ t)
    show IsConj (φ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.symm.trans (μ.trans γ))))) _
    rw [hφ _ (γ'.symm.trans (μ₀.trans γ')) (Path.trans_mem hγs (Path.trans_mem hμ₀ hγ))
      fun t => ?_, hL, hM _ _ hγs (Path.trans_mem hμ₀ hγ), hM _ _ hμ₀ hγ, unop_mul, unop_mul]
    swap
    · simp only [Path.trans_apply]
      split_ifs <;> first | rfl | exact hval _
    have hone : Ψ _ _ γ'.symm * Ψ _ _ γ' = 1 := by
      have h1 : Ψ _ _ (Path.refl (base n)) = 1 := hC _ fun _ => base_mem_pageCut n
      rw [← hM _ _ hγs hγ, ← h1]
      refine hH _ _ (Path.trans_mem hγs hγ) (fun _ => base_mem_page n) ?_
      refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => rfl)
        ⟨(Path.Homotopy.reflSymmTrans (γ'.subtypeMk hγ)).symm⟩
      refine Subtype.ext ?_
      simp only [Path.trans_apply, Path.subtypeMk, Path.coe_mk', ContinuousMap.coe_mk]
      split_ifs <;> rfl
    have h2 : (Ψ _ _ γ').unop⁻¹ = (Ψ _ _ γ'.symm).unop :=
      inv_eq_of_mul_eq_one_right (by rw [← unop_mul, hone, unop_one])
    rw [← h2]
    exact (isConj_iff.2 ⟨_, rfl⟩).symm
  refine ⟨φ, fun k q μ γ hμ => ?_, fun {q} μ γ hμ => ?_, fun w => ?_⟩
  · have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have h := hcarry (slotCircle k.val (1 / 8))
      (slotCircle_mem_page k (by norm_num) le_rfl) (fun t => by
        have := (abs_le.1 (abs_re_slotCircle_sub_le k.val (by norm_num : (0 : ℝ) < 1 / 8) t)).2
        linarith) μ γ hμ
    rwa [cocycle_slotCircle hM hH hC hS k (by norm_num) le_rfl, unop_op] at h
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hmem : ∀ t, (rimCircle n).symm t ∈ page n := fun t => rimCircle_mem_page hn _
    have h := hcarry (rimCircle n).symm hmem (fun t => by
      rw [Path.symm_apply, Function.comp_apply, re_rimCircle, rimCentre]
      nlinarith [Real.sin_le_one (2 * Real.pi * ((σ t : I) : ℝ))]) μ γ hμ
    have hinv : Ψ _ _ (rimCircle n).symm * Ψ _ _ (rimCircle n) = 1 := by
      have hc : (rimCentre n : ℂ) - ((n : ℝ) / 2 : ℝ) * Complex.I ∈ pageCut n :=
        mem_pageCut_of_im_neg (by simp [rimCentre]; linarith) (by simp; linarith)
      have h1 : Ψ _ _ (Path.refl _) = 1 := hC (Path.refl _) fun _ => hc
      have hsrc := rimCircle_mem_page hn 0
      rw [(rimCircle n).source] at hsrc
      rw [← hM _ _ hmem (rimCircle_mem_page hn), ← h1]
      refine hH _ _ (Path.trans_mem hmem (rimCircle_mem_page hn))
        (fun _ => hsrc) ?_
      refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => rfl)
        ⟨(Path.Homotopy.reflSymmTrans ((rimCircle n).subtypeMk (rimCircle_mem_page hn))).symm⟩
      refine Subtype.ext ?_
      simp only [Path.trans_apply, Path.subtypeMk, Path.coe_mk', ContinuousMap.coe_mk]
      split_ifs <;> rfl
    rw [eq_inv_of_mul_eq_one_left hinv, cocycle_rimCircle hM hH hC hS hn, unop_inv, unop_op] at h
    exact h
  · intro h hh hb g
    induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
    let l : Path (base n) (base n) := (p.map (continuous_subtype_val.comp e.continuous)).cast
      (congrArg Subtype.val he).symm (congrArg Subtype.val he).symm
    have hl : ∀ t, l t ∈ page n := fun t => (e (p t)).2
    have heq : ∀ x : Compl n, (e (h x) : ℂ) = wordMap w w.length (e x : ℂ) := by
      intro x
      obtain ⟨z, hz, hzn⟩ := exists_coe_of_mem_compl x
      have hzm : (z : OnePoint ℂ) ∈ (branchSet n)ᶜ := hz ▸ x.2
      obtain rfl : (⟨z, hzm⟩ : Compl n) = x := Subtype.ext hz
      by_cases hre : z.re ≤ (n : ℝ) - 1 / 4
      · rw [planePage_coe hzm hre]
        have hm : ((wordMap w w.length z : ℂ) : OnePoint ℂ) ∈ (branchSet n)ᶜ :=
          hh z hzm ▸ (h ⟨z, hzm⟩).2
        rw [show h ⟨z, hzm⟩ = ⟨_, hm⟩ from Subtype.ext (hh z hzm)]
        refine planePage_coe hm (le_of_not_gt fun hgt => ?_)
        have hfix := wordMap_of_le_re w w.length (p := wordMap w w.length z) (by linarith)
        have h3 := congrArg (wordInv w w.length) hfix
        rw [wordInv_wordMap, wordInv_wordMap] at h3
        linarith [h3 ▸ hgt]
      · have hfix : wordMap w w.length z = z := wordMap_of_le_re w _ (by linarith)
        rw [show h ⟨z, hzm⟩ = ⟨_, hzm⟩ from Subtype.ext (by rw [hh z hzm, hfix])]
        refine (wordMap_of_le_re w _ ?_).symm
        show (n : ℝ) - 1 / 2 ≤ squeeze ((n : ℝ) - 1 / 4) z.re
        rw [squeeze, if_neg hre]
        have : 0 ≤ (z.re - ((n : ℝ) - 1 / 4)) / (1 + 4 * (z.re - ((n : ℝ) - 1 / 4))) :=
          div_nonneg (by linarith) (by linarith)
        linarith
    let l' : Path (base n) (base n) :=
      ((p.map h.continuous).map (continuous_subtype_val.comp e.continuous)).cast
        (by rw [hb]; exact (congrArg Subtype.val he).symm)
        (by rw [hb]; exact (congrArg Subtype.val he).symm)
    have hl' : ∀ t, l' t ∈ page n := fun t => (e (h (p t))).2
    rw [FundamentalGroup.mapOfEq_apply]
    refine Eq.trans ?_ (Eq.trans (map_loopClass_wordMap hA w l l' hl hl' fun t => heq (p t))
      (congrArg _ (hφ p l hl fun t => rfl).symm))
    exact hφ ((p.map h.continuous).cast hb.symm hb.symm) l' hl' fun t => rfl

end Surface.BirmanHilden
