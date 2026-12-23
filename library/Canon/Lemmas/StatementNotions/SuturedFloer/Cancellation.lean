/-
Finitely generated abelian groups cancel from products.
-/
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Cancellation of finitely generated abelian groups

If `X × C` and `Y × C` are isomorphic abelian groups and `C` is finitely generated, then `X` and `Y`
are isomorphic (P. M. Cohn and E. A. Walker).  It is enough to cancel `ℤ` and the cyclic groups of
prime power order.

## Main results

* `StatementNotions.SuturedFloer.nonempty_addEquiv_of_prod`: the cancellation.
-/

open scoped DirectSum

noncomputable section

namespace StatementNotions.SuturedFloer

/-- The group `C` cancels from products. -/
def Cancels (C : Type) [AddCommGroup C] : Prop :=
  ∀ (X Y : Type) [AddCommGroup X] [AddCommGroup Y], (X × C ≃+ Y × C) → Nonempty (X ≃+ Y)

variable {X Y C D : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C] [AddCommGroup D]

theorem Cancels.congr (h : Cancels C) (e : C ≃+ D) : Cancels D := fun X Y _ _ f =>
  h X Y (((AddEquiv.refl X).prodCongr e).trans (f.trans ((AddEquiv.refl Y).prodCongr e.symm)))

theorem Cancels.prod (h : Cancels C) (h' : Cancels D) : Cancels (C × D) := fun X Y _ _ f =>
  let ⟨e⟩ := h' _ _ (AddEquiv.prodAssoc.trans (f.trans AddEquiv.prodAssoc.symm))
  h X Y e

theorem cancels_of_subsingleton [Subsingleton C] : Cancels C := fun _ _ _ _ f =>
  have : Unique C := uniqueOfSubsingleton 0
  ⟨AddEquiv.prodUnique.symm.trans (f.trans AddEquiv.prodUnique)⟩

/-- If the corner of the inverse is bijective, the opposite corner is so too. -/
theorem nonempty_addEquiv_of_bijective_corner (e : X × C ≃+ Y × C)
    (h : Function.Bijective fun c : C => (e.symm (0, c)).2) : Nonempty (X ≃+ Y) := by
  let f : X →+ Y := (AddMonoidHom.fst Y C).comp (e.toAddMonoidHom.comp (AddMonoidHom.inl X C))
  refine ⟨AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, fun y => ?_⟩⟩
  · have h1 : e (x, 0) = (0, (e (x, 0)).2) := Prod.ext hx rfl
    have h2 : (e.symm (0, (e (x, 0)).2)).2 = (e.symm (0, 0)).2 := by
      rw [← h1, e.symm_apply_apply]
      exact (congrArg Prod.snd (map_zero e.symm)).symm
    have h3 : (e (x, 0)).2 = 0 := h.1 h2
    rw [h3] at h1
    exact congrArg Prod.fst ((map_eq_zero_iff e e.injective).1 h1)
  · obtain ⟨c, hc⟩ := h.2 (-(e.symm (y, 0)).2)
    have h1 : e.symm (y, c) = ((e.symm (y, c)).1, 0) := by
      refine Prod.ext rfl ?_
      have : ((y, c) : Y × C) = (y, 0) + (0, c) := by simp
      rw [this, map_add, Prod.snd_add, show (e.symm (0, c)).2 = _ from hc, add_neg_cancel]
    refine ⟨(e.symm (y, c)).1, ?_⟩
    change (e ((e.symm (y, c)).1, 0)).1 = y
    rw [← h1, e.apply_symm_apply]

/-- The elements of a cyclic group of prime power order are units or nilpotent. -/
theorem isUnit_or_isNilpotent_zmod {p : ℕ} (hp : p.Prime) (k : ℕ) (a : ZMod (p ^ k)) :
    IsUnit a ∨ IsNilpotent a := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a]
  by_cases h : p ∣ a.val
  · obtain ⟨b, hb⟩ := h
    exact Or.inr ⟨k, by rw [hb, ← Nat.cast_pow, mul_pow, Nat.cast_mul, ZMod.natCast_self, zero_mul]⟩
  · exact Or.inl (ZMod.unitOfCoprime _ (((hp.coprime_iff_not_dvd).2 h).symm.pow_right k)).isUnit

/-- Cyclic groups of prime power order cancel. -/
theorem cancels_zmod {p : ℕ} (hp : p.Prime) (k : ℕ) : Cancels (ZMod (p ^ k)) := fun X Y _ _ e => by
  have hone : ∀ f : ZMod (p ^ k) →+ ZMod (p ^ k), ∀ c, f c = c * f 1 := fun f c => by
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    rw [← ZMod.natCast_zmod_val c, ← nsmul_one, map_nsmul, nsmul_eq_mul, nsmul_one]
  have hbij : ∀ (e : X × ZMod (p ^ k) ≃+ Y × ZMod (p ^ k)), IsUnit (e.symm (0, 1)).2 →
      Nonempty (X ≃+ Y) := fun e he => by
    refine nonempty_addEquiv_of_bijective_corner e ?_
    have h := hone ((AddMonoidHom.snd X _).comp (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr Y _)))
    rw [show (fun c => (e.symm (0, c)).2) = fun c => c * (e.symm (0, 1)).2 from funext h]
    exact (Units.mulRight_bijective he.unit)
  rcases isUnit_or_isNilpotent_zmod hp k (e.symm (0, 1)).2 with h | h
  · exact hbij e h
  -- shear the second product by a corner of the isomorphism
  let b : ZMod (p ^ k) →+ Y :=
    (AddMonoidHom.fst Y _).comp (e.toAddMonoidHom.comp (AddMonoidHom.inr X _))
  let σ : Y × ZMod (p ^ k) ≃+ Y × ZMod (p ^ k) :=
    { toFun := fun v => (v.1 - b v.2, v.2)
      invFun := fun v => (v.1 + b v.2, v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      map_add' := fun v w => by ext <;> simp [add_sub_add_comm] }
  refine hbij (e.trans σ) ?_
  have h0 : e.symm (b 1, 0) + e.symm (0, (e (0, 1)).2) = (0, 1) := by
    rw [← map_add, e.symm_apply_eq]
    ext <;> simp [b]
  have h1 : (e.symm (0, (e (0, 1)).2)).2 = (e (0, 1)).2 * (e.symm (0, 1)).2 :=
    hone ((AddMonoidHom.snd X _).comp (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr Y _))) _
  have h2 : ((e.trans σ).symm (0, 1)).2 =
      1 + (e.symm (0, 1)).2 * (1 - (e (0, 1)).2) := by
    have : (e.trans σ).symm (0, 1) = e.symm (b 1, 0) + e.symm (0, 1) := by
      rw [← map_add]
      simp [σ]
    rw [this, Prod.snd_add]
    have h3 := congrArg Prod.snd h0
    rw [Prod.snd_add, h1] at h3
    linear_combination h3
  rw [h2]
  exact (Commute.isNilpotent_mul_right (Commute.all _ _) h).isUnit_one_add

/-- Surjective maps to the integers have isomorphic kernels. -/
theorem nonempty_ker_equiv_ker {G : Type} [AddCommGroup G] {f g : G →ₗ[ℤ] ℤ}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Nonempty (LinearMap.ker f ≃ₗ[ℤ] LinearMap.ker g) := by
  let L : Submodule ℤ (ℤ × ℤ) := LinearMap.range (f.prod g)
  let ψ : G →ₗ[ℤ] L := (f.prod g).rangeRestrict
  obtain ⟨s, hs⟩ := Module.projective_lifting_property ψ LinearMap.id
    (f.prod g).surjective_rangeRestrict
  have hs' : ∀ l, ψ (s l) = l := fun l => LinearMap.congr_fun hs l
  have key : ∀ q : L →ₗ[ℤ] ℤ, Nonempty (LinearMap.ker (q ∘ₗ ψ) ≃ₗ[ℤ]
      LinearMap.ker ψ × LinearMap.ker q) := fun q => by
    refine ⟨LinearEquiv.ofBijective
      (LinearMap.prod
        ((LinearMap.id - s ∘ₗ ψ).restrict (p := LinearMap.ker (q ∘ₗ ψ)) fun v _ => by
          simp [hs'])
        (ψ.restrict fun v hv => hv)) ⟨?_, ?_⟩⟩
    · refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
      have h1 : v.1 - s (ψ v.1) = 0 := congrArg (fun w => w.1.1) hv
      have h2 : ψ v.1 = 0 := congrArg (fun w => w.2.1) hv
      simpa [h2] using h1
    · rintro ⟨⟨k, hk⟩, l, hl⟩
      have hk' : ψ k = 0 := hk
      have hψ : ψ (k + s l) = l := by rw [map_add, hk', hs', zero_add]
      refine ⟨⟨k + s l, (congrArg q hψ).trans hl⟩, ?_⟩
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext hψ)
      change k + s l - s (ψ (k + s l)) = k
      rw [hψ, add_sub_cancel_right]
  have hrank : ∀ q : L →ₗ[ℤ] ℤ, Function.Surjective q →
      Module.finrank ℤ (LinearMap.ker q) + 1 = Module.finrank ℤ L := fun q hq => by
    have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker q)
    rw [(q.quotKerEquivOfSurjective hq).finrank_eq, Module.finrank_self] at h
    omega
  let p : L →ₗ[ℤ] ℤ := LinearMap.fst ℤ ℤ ℤ ∘ₗ L.subtype
  let q : L →ₗ[ℤ] ℤ := LinearMap.snd ℤ ℤ ℤ ∘ₗ L.subtype
  have hp : p ∘ₗ ψ = f := rfl
  have hq : q ∘ₗ ψ = g := rfl
  obtain ⟨a⟩ := key p
  obtain ⟨b⟩ := key q
  have hp' := hrank p (Function.Surjective.of_comp (g := ψ) hf)
  have hq' := hrank q (Function.Surjective.of_comp (g := ψ) hg)
  have c : LinearMap.ker p ≃ₗ[ℤ] LinearMap.ker q := LinearEquiv.ofFinrankEq _ _ (by omega)
  exact ⟨a.trans (((LinearEquiv.refl ℤ _).prodCongr c).trans b.symm)⟩

/-- The integers cancel. -/
theorem cancels_int : Cancels ℤ := fun X Y _ _ e => by
  have key : ∀ {Z : Type} [AddCommGroup Z] (e : Z × ℤ ≃+ Y × ℤ),
      Nonempty (Z ≃+ LinearMap.ker (LinearMap.snd ℤ Z ℤ ∘ₗ e.symm.toIntLinearEquiv.toLinearMap)) :=
    fun {Z} _ e => ⟨AddEquiv.ofBijective
      ((e.toAddMonoidHom.comp (AddMonoidHom.inl Z ℤ)).codRestrict _ fun x => by simp)
      ⟨fun x y h => congrArg Prod.fst (e.injective (congrArg Subtype.val h)),
        fun ⟨v, hv⟩ => ⟨(e.symm v).1, Subtype.ext
          (e.symm.injective ((e.symm_apply_apply _).trans (Prod.ext rfl (Eq.symm hv))))⟩⟩⟩
  obtain ⟨a⟩ := nonempty_ker_equiv_ker
    (f := LinearMap.snd ℤ X ℤ ∘ₗ e.symm.toIntLinearEquiv.toLinearMap)
    (g := LinearMap.snd ℤ Y ℤ ∘ₗ (AddEquiv.refl (Y × ℤ)).symm.toIntLinearEquiv.toLinearMap)
    (fun n => ⟨e (0, n), by simp⟩) fun n => ⟨(0, n), rfl⟩
  obtain ⟨b⟩ := key e
  obtain ⟨c⟩ := key (AddEquiv.refl (Y × ℤ))
  exact ⟨b.trans (a.toAddEquiv.trans c.symm)⟩

/-- Finite products of groups that cancel do so. -/
theorem cancels_pi : ∀ {n : ℕ} {A : Fin n → Type} [∀ i, AddCommGroup (A i)],
    (∀ i, Cancels (A i)) → Cancels (∀ i, A i)
  | 0, _, _, _ => cancels_of_subsingleton
  | _ + 1, A, _, h => ((h 0).prod (cancels_pi fun i => h i.succ)).congr
      (Fin.consLinearEquiv ℤ A).toAddEquiv

/-- **Finitely generated abelian groups cancel from products.** -/
theorem nonempty_addEquiv_of_prod [AddGroup.FG C] (e : X × C ≃+ Y × C) : Nonempty (X ≃+ Y) := by
  obtain ⟨n, ι, _, p, hp, k, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod C
  have h₁ : Cancels (Fin n →₀ ℤ) := (cancels_pi fun _ => cancels_int).congr
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).symm.toAddEquiv
  have h₂ : Cancels (⨁ i : ι, ZMod (p i ^ k i)) := by
    let c := Fintype.equivFin ι
    exact (cancels_pi fun i => cancels_zmod (hp (c.symm i)) (k (c.symm i))).congr
      ((DirectSum.equivCongrLeft (β := fun i => ZMod (p i ^ k i)) c).trans
        (DirectSum.addEquivProd _)).symm
  exact ((h₁.prod h₂).congr f.symm) X Y e

end StatementNotions.SuturedFloer

end
