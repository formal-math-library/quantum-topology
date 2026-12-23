/-
A strand homotopic into the capped surface, in the tree of the compressing disc.
-/
import Canon.Lemmas.GroupTheory.TreeAction.InvariantTree
import Canon.Lemmas.GroupTheory.TreeAction.OneEdgeOrbit
import Canon.Lemmas.Manifold3.CyclicSurgery.Strands
import Canon.Lemmas.Manifold3.CyclicSurgery.StrandsSeparating
import Canon.Lemmas.Port.GroupTheory.SurfaceGroupPairs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# No strand is homotopic into the capped surface: the tree of the disc

A compressing disc of the tubed surface gives a tree of the group of the side, in which the group
`G` of the surface has one orbit of edges.  So `G` is `A * ℤ` or `A * B` for the stabilisers of
the ends of an edge, which embed in the surface group by the Freiheitssatz.  In the second case
one factor has non-zero degree over the surface group and so carries all `2 g` classes.  The other
factor, residually free as a subgroup of a surface group, then is cyclic, or it maps onto `ℤ²` and
carries two classes more, one more than the circle can kill.

## Main results

* `Manifold3.CyclicSurgery.image_notMem_range_of_tree`: from the tree of the tubed surface;
* `Manifold3.CyclicSurgery.image_notMem_range_of_tube`: from the tree of the side.

This file contains lemmas and auxiliary definitions only.
-/

open Monoid MulAction Port.SurfaceWord SimpleGraph TreeAction TreeSpelling
open scoped commutatorElement

universe u

namespace Manifold3.CyclicSurgery

/-- The group of a closed orientable surface is residually free. -/
theorem exists_hom_freeGroup_ne_one {g : ℕ} {C : Type*} [Group C]
    {π : FreeGroup (Fin g × Fin 2) →* C} (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure {orientableWord g}) {γ : C} (hγ : γ ≠ 1) :
    ∃ f : C →* FreeGroup (Fin 2), f γ ≠ 1 := by
  let e : C ≃* Port.CharacterVariety.CharacterRigidity.SurfaceGroup g :=
    (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hker)
  obtain ⟨f, hf⟩ := exists_hom_freeGroup_orientableWord g (w := e γ)
    fun h => hγ (e.injective (h.trans (map_one e).symm))
  exact ⟨f.comp e.toMonoidHom, hf⟩

/-- A finitely generated residually free locally indicable group is trivial, infinite cyclic or
maps onto `ℤ²`. -/
theorem subsingleton_or_int_or_surjective {B : Type*} [Group B] [Group.FG B]
    (hB : IsLocallyIndicable B) (hres : ∀ x : B, x ≠ 1 → ∃ f : B →* FreeGroup (Fin 2), f x ≠ 1) :
    Subsingleton B ∨ Nonempty (B ≃* Multiplicative ℤ) ∨
      ∃ α : B →* Multiplicative (Fin 2 → ℤ), Function.Surjective α := by
  by_cases hcomm : ∀ x y : B, x * y = y * x
  swap
  · -- a free image that is not abelian
    simp only [not_forall] at hcomm
    obtain ⟨x, y, hxy⟩ := hcomm
    obtain ⟨f, hf⟩ := hres ⁅x, y⁆ fun h => hxy (commutatorElement_eq_one_iff_mul_comm.1 h)
    let e := IsFreeGroup.toFreeGroup f.range
    have hX : Nontrivial (IsFreeGroup.Generators f.range) := by
      refine not_subsingleton_iff_nontrivial.1 fun hsub => hf ?_
      have hcommF : ∀ u v : FreeGroup (IsFreeGroup.Generators f.range), Commute u v := fun u v => by
        induction u using FreeGroup.induction_on with
        | C1 => exact Commute.one_left v
        | of a =>
          induction v using FreeGroup.induction_on with
          | C1 => exact Commute.one_right _
          | of b => exact Subsingleton.elim a b ▸ Commute.refl _
          | inv_of b hb => exact hb.inv_right
          | mul p q hp hq => exact hp.mul_right hq
        | inv_of a ha => exact ha.inv_left
        | mul p q hp hq => exact hp.mul_left hq
      have h1 : ⁅e ⟨f x, x, rfl⟩, e ⟨f y, y, rfl⟩⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.2 (hcommF _ _)
      rw [← map_commutatorElement, ← map_one e] at h1
      rw [map_commutatorElement]
      exact congrArg Subtype.val (e.injective h1)
    classical
    obtain ⟨a, b, hab⟩ := hX
    let c : FreeGroup (IsFreeGroup.Generators f.range) →* Multiplicative (Fin 2 → ℤ) :=
      FreeGroup.lift fun i => Multiplicative.ofAdd
        ![if i = a then 1 else 0, if i = b then 1 else 0]
    refine Or.inr (Or.inr ⟨(c.comp e.toMonoidHom).comp f.rangeRestrict, fun v => ?_⟩)
    obtain ⟨u, hu⟩ := f.rangeRestrict_surjective
      (e.symm (FreeGroup.of a ^ v.toAdd 0 * FreeGroup.of b ^ v.toAdd 1))
    refine ⟨u, ?_⟩
    apply Multiplicative.toAdd.injective
    ext j
    fin_cases j <;> simp [hu, c, hab, hab.symm]
  let : CommGroup B := { ‹Group B› with mul_comm := hcomm }
  have : IsMulTorsionFree B := IsMulTorsionFree.of_not_isOfFinOrder fun x hx hfin => by
    obtain ⟨n, hn, hxn⟩ := hfin.exists_pow_eq_one
    obtain ⟨ψ, hψ⟩ := hB (Subgroup.zpowers x) ⟨{x}, by simp [Subgroup.zpowers_eq_closure]⟩
      fun h => hx (Subgroup.zpowers_eq_bot.1 h)
    refine hψ (MonoidHom.ext fun y => ?_)
    obtain ⟨k, hk⟩ := y.2
    have hy : y ^ n = 1 := Subtype.ext (by
      show (y : B) ^ n = 1
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxn, one_zpow])
    have h1 : (ψ y) ^ n = 1 := by rw [← map_pow, hy, map_one]
    exact (pow_eq_one_iff_left hn.ne').1 h1
  have : Module.Finite ℤ (Additive B) := Module.Finite.iff_addGroup_fg.2 inferInstance
  have β := Module.finBasis ℤ (Additive B)
  generalize hn : Module.finrank ℤ (Additive B) = n at β
  rcases n with _ | _ | n
  · have := β.repr.toEquiv.subsingleton
    exact Or.inl (Additive.ofMul (α := B)).subsingleton
  · exact Or.inr (Or.inl ⟨AddEquiv.toMultiplicativeRight
      (β.equivFun.toAddEquiv.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).toAddEquiv)⟩)
  · refine Or.inr (Or.inr ⟨AddMonoidHom.toMultiplicativeRight
      (((LinearMap.funLeft ℤ ℤ (Fin.castAdd n)).toAddMonoidHom.comp
        (LinearMap.funLeft ℤ ℤ (finCongr (by omega : 2 + n = n + 1 + 1))).toAddMonoidHom).comp
        β.equivFun.toAddMonoidHom), ?_⟩)
    exact (Multiplicative.ofAdd.surjective.comp
      (((LinearMap.funLeft_surjective_of_injective ℤ ℤ _ (Fin.castAdd_injective 2 n)).comp
        (LinearMap.funLeft_surjective_of_injective ℤ ℤ _ (finCongr _).injective)).comp
        β.equivFun.surjective)).comp Additive.ofMul.surjective

variable {g : ℕ} {C : Type*} [Group C] {π : FreeGroup (Fin g × Fin 2) →* C}

/-- The strand lemma for a free product with `ℤ` that maps onto the surface group. -/
theorem false_of_coprodInt (hg : g ≠ 0) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure {orientableWord g}) {A : Type*} [Group A]
    (hA : IsLocallyIndicable A) (h : CoprodInt A →* C)
    (ν : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →* CoprodInt A)
    (hrel : ν (tubedRelator (orientableWord g)) = 1) (hinj : Function.Injective (ν.comp offCircle))
    (hc : h.ker = Subgroup.normalClosure {ν (circleGen (Fin g × Fin 2))})
    (hsurf : ∀ x, h (ν (FreeGroup.of (Sum.inl x))) = π (FreeGroup.of x)) : False := by
  refine image_notMem_range hg π hπ hker hA (MonoidHom.id C) Function.injective_id h ν hrel hinj
    hc hsurf ⟨_, rfl⟩ (fun x hx => ?_) ⟨_, rfl⟩
  clear hx
  induction x using Coprod.induction_on with
  | inl a => exact ⟨Coprod.inl ⟨a, ⟨_, rfl⟩⟩, by simp⟩
  | inr n => exact ⟨Coprod.inr n, by simp⟩
  | mul x y hx hy => exact mul_mem hx hy

/-- Beside a factor of non-zero degree the other is cyclic, so the circle does not survive. -/
theorem false_of_seeing (hg : g ≠ 0) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure {orientableWord g}) {A B : Type*} [Group A]
    [Group B] (hA : IsLocallyIndicable A) (hB : IsLocallyIndicable B)
    (h : Coprod A B →* C) (hBi : Function.Injective (h.comp Coprod.inr))
    (ν : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →* Coprod A B)
    (hν : Function.Surjective ν) (hrel : ν (tubedRelator (orientableWord g)) = 1)
    (hinj : Function.Injective (ν.comp offCircle))
    (hc : h.ker = Subgroup.normalClosure {ν (circleGen (Fin g × Fin 2))})
    (hsurf : ∀ x, h (ν (FreeGroup.of (Sum.inl x))) = π (FreeGroup.of x))
    (hout : ν (circleGen (Fin g × Fin 2)) ∉ (Coprod.inl : A →* Coprod A B).range)
    (hsee : ∀ χ : C →* Multiplicative ℚ, χ.comp (h.comp Coprod.inl) = 1 → χ = 1) : False := by
  have : Group.FG B := Group.fg_of_surjective (f := Coprod.snd.comp ν)
    (Coprod.snd_surjective.comp hν)
  have hres : ∀ x : B, x ≠ 1 → ∃ f : B →* FreeGroup (Fin 2), f x ≠ 1 := fun x hx =>
    let ⟨f, hf⟩ := exists_hom_freeGroup_ne_one hπ hker fun he => hx (hBi (he.trans (map_one _).symm))
    ⟨f.comp (h.comp Coprod.inr), hf⟩
  rcases subsingleton_or_int_or_surjective hB hres with _ | ⟨⟨e⟩⟩ | ⟨α, hα⟩
  · refine hout ?_
    generalize ν (circleGen (Fin g × Fin 2)) = x
    induction x using Coprod.induction_on with
    | inl a => exact ⟨a, rfl⟩
    | inr b => simp [Subsingleton.elim b 1]
    | mul x y hx hy => exact mul_mem hx hy
  · let E : Coprod A B →* CoprodInt A := Coprod.map (MonoidHom.id A) e.toMonoidHom
    let E' : CoprodInt A →* Coprod A B := Coprod.map (MonoidHom.id A) e.symm.toMonoidHom
    have hE : E'.comp E = MonoidHom.id _ :=
      Coprod.hom_ext (MonoidHom.ext fun a => by simp [E, E'])
        (MonoidHom.ext fun b => by simp [E, E'])
    have hE' : E.comp E' = MonoidHom.id _ :=
      Coprod.hom_ext (MonoidHom.ext fun a => by simp [E, E'])
        (MonoidHom.ext fun b => by simp [E, E'])
    have hEi : Function.Injective E :=
      Function.LeftInverse.injective (DFunLike.congr_fun hE)
    have hEs : Function.Surjective E :=
      Function.RightInverse.surjective (DFunLike.congr_fun hE')
    refine false_of_coprodInt hg hπ hker hA (h.comp E') (E.comp ν) (by simp [hrel])
      (hEi.comp hinj) ?_ fun x => ?_
    · rw [← MonoidHom.comap_ker, hc,
        show Subgroup.comap E' = Subgroup.map E from funext fun K => ?_]
      · rw [Subgroup.map_normalClosure _ _ hEs, Set.image_singleton]
        rfl
      · exact (Subgroup.map_equiv_eq_comap_symm
          (MonoidHom.toMulEquiv E E' hE hE') K).symm
    · simp [show E' (E (ν (FreeGroup.of (Sum.inl x)))) = ν (FreeGroup.of (Sum.inl x)) from
        DFunLike.congr_fun hE _, hsurf]
  · exact false_of_values hπ hker Coprod.inl Coprod.inr (h.comp Coprod.inl) hα hsee
      (fun f f' => ⟨Coprod.lift f f', by ext; simp, by ext; simp⟩)
      (fun φ φ' e e' => Coprod.hom_ext e e')
      (Sum.elim (fun x => ν (FreeGroup.of (Sum.inl x)))
        fun _ : Unit => ν (circleGen (Fin g × Fin 2)))
      (fun φ hφ => eq_one_of_values hπ hc hsurf φ (fun x => hφ (.inl x)) (hφ (.inr ())))
      (by simp; omega)

/-- No strand is homotopic into the capped surface: the tree of the tubed surface. -/
theorem image_notMem_range_of_tree (hg : g ≠ 0) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure {orientableWord g}) {G : Type u} [Group G] {Q : Type*}
    [Group Q] (p : G →* Q) (ι : C →* Q) (hι : Function.Injective ι)
    (νG : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →* G) (hνG : Function.Surjective νG)
    (hrelG : νG (tubedRelator (orientableWord g)) = 1)
    (hinjG : Function.Injective (νG.comp offCircle))
    (hp : p.ker = Subgroup.normalClosure {νG (circleGen (Fin g × Fin 2))})
    (hsurf : ∀ x, p (νG (FreeGroup.of (Sum.inl x))) = ι (π (FreeGroup.of x)))
    {W : Type u} [MulAction G W] {T : SimpleGraph W} (hTW : IsFreeOnEdges G T) {a' b' : W}
    (hab' : T.Adj a' b') (hone' : ∀ ⦃x y⦄, T.Adj x y → ∃ γ : G, s(γ • a', γ • b') = s(x, y))
    (hlocW : ∀ v : W, IsLocallyIndicable (stabilizer G v))
    (hr : ∀ v : W, νG (circleGen (Fin g × Fin 2)) • v ≠ v) :
    p (νG (tubeGen (Fin g × Fin 2))) ∉ ι.range := by
  rintro ⟨γt, hγt⟩
  let r : G := νG (circleGen (Fin g × Fin 2))
  have hpc : p r = 1 := MonoidHom.mem_ker.1 (hp ▸ Subgroup.subset_normalClosure rfl)
  -- the map to the surface group
  have hmem : ∀ γ : G, p γ ∈ ι.range := by
    intro γ
    obtain ⟨w, rfl⟩ := hνG γ
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of x =>
      rcases x with x | j
      · exact ⟨_, (hsurf x).symm⟩
      · fin_cases j
        · exact ⟨1, by rw [map_one]; exact hpc.symm⟩
        · exact ⟨γt, hγt⟩
    | inv_of x hx => simpa using inv_mem hx
    | mul u v hu hv => simpa using mul_mem hu hv
  let h : G →* C :=
    (MonoidHom.ofInjective hι).symm.toMonoidHom.comp (p.codRestrict _ hmem)
  have hιh : ∀ γ, ι (h γ) = p γ := fun γ =>
    congrArg Subtype.val ((MonoidHom.ofInjective hι).apply_symm_apply ⟨_, hmem γ⟩)
  have hh : ∀ x, h (νG (FreeGroup.of (Sum.inl x))) = π (FreeGroup.of x) := fun x =>
    hι ((hιh _).trans (hsurf x))
  have hkerh : h.ker = Subgroup.normalClosure {r} := by
    rw [← hp]
    ext γ
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← hιh, map_eq_one_iff ι hι]
  by_cases hN : ∃ γ : G, γ • a' = b'
  · obtain ⟨γ, hγ⟩ := hN
    rw [← hγ] at hab' hone'
    let e := MulEquiv.ofBijective _ (hTW.bijective_lift_zpowers hab' hone')
    refine false_of_coprodInt hg hπ hker (hlocW a') (h.comp e.toMonoidHom)
      (e.symm.toMonoidHom.comp νG) (by simp [hrelG]) (e.symm.injective.comp hinjG) ?_
      fun x => by simp [hh]
    rw [← MonoidHom.comap_ker, hkerh, ← e.symm_symm, ← Subgroup.map_equiv_eq_comap_symm' e.symm,
      Subgroup.map_normalClosure _ _ e.symm.surjective, Set.image_singleton]
    rfl
  simp only [not_exists] at hN
  let e := MulEquiv.ofBijective _ (hTW.bijective_lift_stabilizers hab' hone' hN)
  let h₂ : Coprod (stabilizer G a') (stabilizer G b') →* C := h.comp e.toMonoidHom
  let ξ := e.symm.toMonoidHom.comp νG
  have hstinj : ∀ (v : W) (x : stabilizer G v), h x = 1 → x = 1 := fun v x hx => by
    refine Subtype.ext (Subgroup.mem_bot.1 ((hTW.stabilizer_inf_normalClosure hlocW hr v).le
      ⟨x.2, ?_⟩))
    rw [← hkerh]
    exact hx
  have hi₁ : Function.Injective (h₂.comp Coprod.inl) :=
    (injective_iff_map_eq_one _).2 fun x hx => hstinj a' x (by simpa [h₂, e] using hx)
  have hi₂ : Function.Injective (h₂.comp Coprod.inr) :=
    (injective_iff_map_eq_one _).2 fun x hx => hstinj b' x (by simpa [h₂, e] using hx)
  have hξ : ξ (tubedRelator (orientableWord g)) = 1 := by simp [ξ, hrelG]
  have hc₂ : h₂.ker = Subgroup.normalClosure {ξ (circleGen (Fin g × Fin 2))} := by
    rw [← MonoidHom.comap_ker, hkerh, ← e.symm_symm, ← Subgroup.map_equiv_eq_comap_symm' e.symm,
      Subgroup.map_normalClosure _ _ e.symm.surjective, Set.image_singleton]
    rfl
  have hout : ∀ x : stabilizer G a', Coprod.inl x ≠ ξ (circleGen (Fin g × Fin 2)) := fun x hx => by
    have := congrArg e hx
    simp [ξ, e] at this
    exact hr a' (show r • a' = a' by rw [show r = (x : G) from this.symm]; exact x.2)
  have hout' : ∀ x : stabilizer G b', Coprod.inr x ≠ ξ (circleGen (Fin g × Fin 2)) := fun x hx => by
    have := congrArg e hx
    simp [ξ, e] at this
    exact hr b' (show r • b' = b' by rw [show r = (x : G) from this.symm]; exact x.2)
  let ψ : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →* FreeGroup (Fin g × Fin 2) :=
    FreeGroup.lift (Sum.elim FreeGroup.of ![1, Function.surjInv hπ γt])
  have hψ : π.comp ψ = h₂.comp ξ := FreeGroup.ext_hom _ _ fun i => hι <| by
    rcases i with x | j
    · simp [ψ, h₂, ξ, hh]
    · fin_cases j
      · simp [ψ, h₂, ξ, hιh]
        exact hpc.symm
      · simp [ψ, h₂, ξ, hιh, Function.surjInv_eq hπ]
        exact hγt
  have hψs : ψ (tubedRelator (orientableWord g)) = orientableWord g := by
    rw [tubedRelator, map_mul, map_commutatorElement]
    simp only [ψ, FreeGroup.lift_apply_of, Sum.elim_inr, Matrix.cons_val_zero,
      commutatorElement_one_left, mul_one, ← MonoidHom.comp_apply]
    exact DFunLike.congr_fun (FreeGroup.ext_hom _ (MonoidHom.id _) fun x => by simp) _
  obtain ⟨n₁, n₂, hn, ⟨w₁, hw₁, hd₁⟩, w₂, hw₂, hd₂⟩ := SurfaceDegree.exists_degree_split π hg hπ
    hker h₂ (p₁ := FreeGroup.lift id) (p₂ := FreeGroup.lift id)
    (fun x => ⟨FreeGroup.of x, by simp⟩) (fun x => ⟨FreeGroup.of x, by simp⟩)
    (FreeGroup.lift fun x => Function.surjInv hπ ((h₂.comp Coprod.inl) x))
    (FreeGroup.lift fun x => Function.surjInv hπ ((h₂.comp Coprod.inr) x))
    (fun u => DFunLike.congr_fun (FreeGroup.ext_hom (π.comp (FreeGroup.lift fun x =>
        Function.surjInv hπ ((h₂.comp Coprod.inl) x)))
      ((h₂.comp Coprod.inl).comp (FreeGroup.lift id)) fun x => by simp [Function.surjInv_eq hπ]) u)
    (fun u => DFunLike.congr_fun (FreeGroup.ext_hom (π.comp (FreeGroup.lift fun x =>
        Function.surjInv hπ ((h₂.comp Coprod.inr) x)))
      ((h₂.comp Coprod.inr).comp (FreeGroup.lift id)) fun x => by simp [Function.surjInv_eq hπ]) u)
    ξ ψ hψ (mul_mem (map_inl_mem_commutator g (Fin 2))
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))) hξ hψs
  have hξs : Function.Surjective ξ := e.symm.surjective.comp hνG
  have hξi : Function.Injective (ξ.comp offCircle) := e.symm.injective.comp hinjG
  have hξh : ∀ x, h₂ (ξ (FreeGroup.of (Sum.inl x))) = π (FreeGroup.of x) := fun x => by
    simp [h₂, ξ, hh]
  rcases eq_or_ne n₁ 0 with h₁ | h₁
  · let σ := MulEquiv.coprodComm (stabilizer G a') (stabilizer G b')
    have hσ : (h₂.comp σ.symm.toMonoidHom).comp Coprod.inr = h₂.comp Coprod.inl :=
      MonoidHom.ext fun x => by simp [σ]
    refine false_of_seeing hg hπ hker (hlocW b') (hlocW a') (h₂.comp σ.symm.toMonoidHom)
      (hσ ▸ hi₁) (σ.toMonoidHom.comp ξ) (σ.surjective.comp hξs) (by simp [hξ])
      (σ.injective.comp hξi) ?_ (fun x => by simp [hξh]) ?_ fun χ hχ => ?_
    · rw [← MonoidHom.comap_ker, hc₂, ← Subgroup.map_equiv_eq_comap_symm' σ,
        Subgroup.map_normalClosure _ σ.toMonoidHom σ.surjective, Set.image_singleton]
      rfl
    · rintro ⟨x, hx⟩
      exact hout' x (σ.injective (by simpa [σ] using hx))
    · refine eq_one_of_comp_eq_one hπ hker (h₂.comp Coprod.inr) (n := n₂) (by omega) hw₂ hd₂ χ ?_
      exact MonoidHom.ext fun x => by simpa [σ] using DFunLike.congr_fun hχ x
  · exact false_of_seeing hg hπ hker (hlocW a') (hlocW b') h₂ hi₂ ξ hξs hξ hξi hc₂ hξh
      (fun ⟨x, hx⟩ => hout x hx)
      (eq_one_of_comp_eq_one hπ hker (h₂.comp Coprod.inl) h₁ hw₁ hd₁)

/-- **No strand is homotopic into the capped surface.** -/
theorem image_notMem_range_of_tube (hg : g ≠ 0) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure {orientableWord g}) {P : Type u} [Group P] {Q : Type*}
    [Group Q] (p : P →* Q) (ι : C →* Q) (hι : Function.Injective ι)
    (ν : FreeGroup ((Fin g × Fin 2) ⊕ Fin 2) →* P)
    (hrel : ν (tubedRelator (orientableWord g)) = 1) (hinj : Function.Injective (ν.comp offCircle))
    (hp : p.ker ≤ Subgroup.normalClosure {ν (circleGen (Fin g × Fin 2))})
    (hpc : p (ν (circleGen (Fin g × Fin 2))) = 1)
    (hsurf : ∀ x, p (ν (FreeGroup.of (Sum.inl x))) = ι (π (FreeGroup.of x)))
    {V : Type u} [MulAction P V] {T : SimpleGraph V} (hT : IsFreeOnEdges P T) {W : Set V}
    (hWc : (T.induce W).Preconnected) (hGW : ∀ γ ∈ ν.range, ∀ v ∈ W, γ • v ∈ W)
    {a b : V} (hab : T.Adj a b) (ha : a ∈ W) (hb : b ∈ W)
    (hone : ∀ ⦃x y⦄, T.Adj x y → ∃ γ : P, s(γ • a, γ • b) = s(x, y))
    (hW : ∀ ⦃x y⦄, T.Adj x y → x ∈ W → y ∈ W → ∀ γ : P, γ • x ∈ W → γ • y ∈ W → γ ∈ ν.range)
    (hloc : ∀ v ∈ W, IsLocallyIndicable (stabilizer ν.range v))
    (hrfix : ∀ v ∈ W, ν (circleGen (Fin g × Fin 2)) • v ≠ v) :
    p (ν (tubeGen (Fin g × Fin 2))) ∉ ι.range := by
  obtain ⟨W₀, _, T₀, a₀, b₀, hT₀, hab₀, hone₀, hloc₀, hr₀, hN, -⟩ :=
    exists_tree_of_invariant hT ν.range (ν.rangeRestrict (circleGen (Fin g × Fin 2))) hWc hGW hab
      ha hb hone hW hloc hrfix
  refine image_notMem_range_of_tree hg hπ hker (p.comp ν.range.subtype) ι hι ν.rangeRestrict
    ν.rangeRestrict_surjective (Subtype.ext hrel)
    (fun x y hxy => hinj (congrArg Subtype.val hxy)) (le_antisymm (fun γ hγ => hN γ (hp hγ))
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hpc))) hsurf hT₀ hab₀ hone₀
    hloc₀ hr₀

end Manifold3.CyclicSurgery
