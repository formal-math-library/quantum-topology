/-
The irreducible weighted representations are the ones of highest weight.
-/
import Canon.Lemmas.RootDatum.HighestWeight.Simple
import Canon.Lemmas.RootDatum.HighestWeight.Singular

/-!
# Classification of irreducible weighted representations

A linear form supported at the weight `l` that vanishes on the images of the lowering operators
gives a map to the coinduced representation of highest weight `l`: a vector goes to the values
of the form on the results of the raising monomials. The image of a finite-dimensional
representation on which the form is not zero is the irreducible representation of highest
weight `l`, so an irreducible representation is known by the weight of its singular line.

## Main results

* `RootPairing.Base.WeightRep.toCoinduced`: the map, with its equivariance.
* `RootPairing.Base.eq_highestSubmodule`: finite-dimensional stable subspaces containing the
  empty word.
* `RootPairing.Base.WeightRep.IsSimple.exists_equiv`: irreducibles with one highest weight are
  isomorphic.
-/

noncomputable section

open Function Finsupp

namespace RootPairing.Base

namespace WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] {b : P.Base} {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : WeightRep k b V)

/-- A linear map that preserves weights and commutes with the operators. -/
structure IsHom (σ : WeightRep k b W) (g : V →ₗ[k] W) : Prop where
  wt_mem : ∀ μ, ∀ x ∈ ρ.wt μ, g x ∈ σ.wt μ
  map_e : ∀ i x, g (ρ.e i x) = σ.e i (g x)
  map_f : ∀ i x, g (ρ.f i x) = σ.f i (g x)

/-- The inverse of a bijective map of representations is one. -/
theorem IsHom.symm {σ : WeightRep k b W} {g : V ≃ₗ[k] W} (hg : ρ.IsHom σ g) :
    σ.IsHom ρ g.symm where
  wt_mem μ y hy := by
    classical
    obtain ⟨x, rfl⟩ := g.surjective y
    show g.symm (g x) ∈ ρ.wt μ
    rw [LinearEquiv.symm_apply_apply]
    have h : g ∘ₗ ρ.component μ = σ.component μ ∘ₗ (g : V →ₗ[k] W) :=
      ρ.hom_ext fun ν z hz => by
        show g (ρ.component μ z) = σ.component μ (g z)
        rw [ρ.component_apply_of_mem μ hz,
          σ.component_apply_of_mem μ (show g z ∈ σ.wt ν from hg.wt_mem ν z hz)]
        split_ifs <;> simp
    have hx : g (ρ.component μ x) = σ.component μ (g x) := LinearMap.congr_fun h x
    rw [σ.component_apply_of_mem μ hy, if_pos rfl] at hx
    exact g.injective hx ▸ ρ.component_mem μ x
  map_e i y := g.injective (by simpa using (hg.map_e i (g.symm y)).symm)
  map_f i y := g.injective (by simpa using (hg.map_f i (g.symm y)).symm)

/-- The composition of maps of representations is one. -/
theorem IsHom.comp {U : Type*} [AddCommGroup U] [Module k U] {σ : WeightRep k b W}
    {τ : WeightRep k b U} {g : W →ₗ[k] U} {h : V →ₗ[k] W} (hg : σ.IsHom τ g)
    (hh : ρ.IsHom σ h) : ρ.IsHom τ (g ∘ₗ h) where
  wt_mem μ x hx := hg.wt_mem μ _ (hh.wt_mem μ x hx)
  map_e i x := by simp [hh.map_e, hg.map_e]
  map_f i x := by simp [hh.map_f, hg.map_f]

variable {ρ}

/-- The image of a map of representations is stable. -/
theorem IsHom.isStable_range {σ : WeightRep k b W} {g : V →ₗ[k] W} (hg : ρ.IsHom σ g) :
    σ.IsStable (LinearMap.range g) where
  le_iSup := by
    rw [LinearMap.range_eq_map, ← ρ.iSup_wt, Submodule.map_iSup]
    refine iSup_le fun μ => le_iSup_of_le μ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨le_iSup (fun ν => (ρ.wt ν).map g) μ ⟨x, hx, rfl⟩, hg.wt_mem μ x hx⟩
  e_mem := by rintro i _ ⟨x, rfl⟩; exact ⟨_, hg.map_e i x⟩
  f_mem := by rintro i _ ⟨x, rfl⟩; exact ⟨_, hg.map_f i x⟩

/-- The kernel of a map of representations is stable. -/
theorem IsHom.isStable_ker {σ : WeightRep k b W} {g : V →ₗ[k] W} (hg : ρ.IsHom σ g) :
    ρ.IsStable (LinearMap.ker g) where
  le_iSup x hx := by
    classical
    obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1
      (ρ.iSup_wt ▸ Submodule.mem_top : x ∈ ⨆ μ, ρ.wt μ)
    rw [← hsum]
    refine Submodule.sum_mem _ fun μ hμ => Submodule.mem_iSup_of_mem μ ⟨?_, hc μ⟩
    have h := congrArg (σ.component μ) (LinearMap.mem_ker.1 hx)
    rw [← hsum, Finsupp.sum, map_sum, map_sum, map_zero, Finset.sum_congr rfl fun ν _ =>
      σ.component_apply_of_mem μ (hg.wt_mem ν _ (hc ν)), Finset.sum_ite_eq', if_pos hμ] at h
    exact h
  e_mem i x hx := by rw [LinearMap.mem_ker] at hx ⊢; rw [hg.map_e, hx, map_zero]
  f_mem i x hx := by rw [LinearMap.mem_ker] at hx ⊢; rw [hg.map_f, hx, map_zero]

variable (ρ)

/-- Applying the raising operators of a word, the first letter first. -/
def raiseVec : List b.support → Module.End k V
  | [] => 1
  | i :: w => raiseVec w * ρ.e i

/-- The weights of raised vectors. -/
theorem raiseVec_mem : ∀ (w : List b.support) {μ : X} {x : V}, x ∈ ρ.wt μ →
    ρ.raiseVec w x ∈ ρ.wt (μ + b.rootSum w)
  | [], μ, x, hx => by simpa [raiseVec] using hx
  | i :: w, μ, x, hx => by
    rw [rootSum_cons, ← add_assoc]
    exact raiseVec_mem w (ρ.e_mem i μ x hx)

variable [Fintype ι] [P.IsReduced] [FiniteDimensional k V]

/-- Long raising monomials vanish in finite dimension. -/
theorem exists_raiseVec_eq_zero :
    ∃ N : ℕ, ∀ w : List b.support, N < w.length → ρ.raiseVec w = 0 := by
  obtain ⟨N, hN⟩ := ρ.exists_height_bound
  refine ⟨N, fun w hw => ρ.hom_ext fun μ x hx => ?_⟩
  rw [LinearMap.zero_apply]
  by_contra h0
  have h1 := abs_le.1 (hN μ ((Submodule.ne_bot_iff _).2 ⟨x, hx, fun h => h0 (by simp [h])⟩))
  have h2 := abs_le.1 (hN _ ((Submodule.ne_bot_iff _).2 ⟨_, ρ.raiseVec_mem w hx, h0⟩))
  simp only [height, map_add, LinearMap.add_apply, b.rootSum_height] at h1 h2
  omega

/-- The values of a linear form on the raising monomials, as a function on words. -/
def toCoinduced (c : V →ₗ[k] k) : V →ₗ[k] (List b.support →₀ k) where
  toFun x := Finsupp.onFinset
    (List.finite_length_le b.support ρ.exists_raiseVec_eq_zero.choose).toFinset
    (fun w => c (ρ.raiseVec w x)) fun w hw => by
      rw [Set.Finite.mem_toFinset]
      exact not_lt.1 fun hlt => hw (by
        rw [ρ.exists_raiseVec_eq_zero.choose_spec w hlt, LinearMap.zero_apply, map_zero])
  map_add' x y := by ext w; simp
  map_smul' r x := by ext w; simp

/-- The value of `toCoinduced` on a word. -/
theorem toCoinduced_apply (c : V →ₗ[k] k) (x : V) (w : List b.support) :
    ρ.toCoinduced c x w = c (ρ.raiseVec w x) :=
  rfl

variable {l : X} {c : V →ₗ[k] k}

/-- A form supported at `l` that kills the lowered vectors gives a map to the coinduced
representation of highest weight `l`. -/
theorem isHom_toCoinduced (hc : ∀ μ, μ ≠ l → ∀ x ∈ ρ.wt μ, c x = 0)
    (hf : ∀ i x, c (ρ.f i x) = 0) : ρ.IsHom (b.coinduced k l) (ρ.toCoinduced c) := by
  have he : ∀ i x, ρ.toCoinduced c (ρ.e i x) = (b.coinduced k l).e i (ρ.toCoinduced c x) :=
    fun i x => Finsupp.ext fun w => by
      rw [coinduced_e_apply, toCoinduced_apply, toCoinduced_apply]
      rfl
  have hwt : ∀ μ, ∀ x ∈ ρ.wt μ, ρ.toCoinduced c x ∈ (b.coinduced k l).wt μ := by
    intro μ x hx w hw
    rw [Finset.mem_coe, Finsupp.mem_support_iff, toCoinduced_apply] at hw
    show b.wordWeight l w = μ
    have hl : μ + b.rootSum w = l := by
      by_contra hne
      exact hw (hc _ hne _ (ρ.raiseVec_mem w hx))
    have hword : ∀ u, b.wordWeight l u = l - b.rootSum u := fun u => by
      induction u with
      | nil => simp [wordWeight]
      | cons i u ih => rw [wordWeight, ih, rootSum_cons]; abel
    rw [hword, ← hl, add_sub_cancel_right]
  have hfg : ∀ w, ∀ j μ, ∀ x ∈ ρ.wt μ, ρ.toCoinduced c (ρ.f j x) w =
      (b.coinduced k l).f j (ρ.toCoinduced c x) w := by
    intro w
    induction w with
    | nil =>
      intro j μ x _
      rw [toCoinduced_apply, show ρ.raiseVec [] (ρ.f j x) = ρ.f j x from rfl, hf]
      symm
      generalize ρ.toCoinduced c x = y
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y z hy hz => simp [hy, hz]
      | single u r =>
        cases u with
        | nil => simp [coinduced, wordLower]
        | cons i u =>
          simp only [coinduced, linearCombination_single, Finsupp.smul_apply, wordLower,
            Finsupp.add_apply]
          rw [mapDomain_of_notMem_range _ _ (by simp)]
          simp
    | cons i w ih =>
      intro j μ x hx
      classical
      rw [← coinduced_e_apply k b l, ← coinduced_e_apply k b l, ← he]
      have h1 := ρ.comm i j μ x hx
      have h2 := (b.coinduced k l).comm i j μ _ (hwt μ x hx)
      rw [sub_eq_iff_eq_add] at h1 h2
      rw [h1, h2, ← he i x, map_add, Finsupp.add_apply, Finsupp.add_apply,
        ih j _ _ (ρ.e_mem i μ x hx)]
      congr 1
      split_ifs <;> simp
  exact ⟨hwt, he, fun j x => LinearMap.congr_fun (f := ρ.toCoinduced c ∘ₗ ρ.f j)
    (g := (b.coinduced k l).f j ∘ₗ ρ.toCoinduced c)
    (ρ.hom_ext fun μ y hy => Finsupp.ext fun w => hfg w j μ y hy) x⟩

end WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] [CharZero k] {b : P.Base} [Fintype ι] [P.IsReduced]

omit [CharZero k] [Fintype ι] [P.IsReduced] in
/-- The highest weight vector generates a subspace contained in every stable subspace
containing it. -/
theorem highestSubmodule_le {l : X} {S : Submodule k (List b.support →₀ k)}
    (hS : (b.coinduced k l).IsStable S) (h : single [] 1 ∈ S) :
    b.highestSubmodule k l ≤ S := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, rfl⟩
  induction w with
  | nil => exact h
  | cons i w ih => exact hS.f_mem i _ ih

/-- A finite-dimensional stable subspace of the coinduced representation that contains the
empty word is the irreducible one of highest weight `l`. -/
theorem eq_highestSubmodule {l : X} {S : Submodule k (List b.support →₀ k)}
    [FiniteDimensional k S] (hS : (b.coinduced k l).IsStable S) (h : single [] 1 ∈ S) :
    S = b.highestSubmodule k l := by
  have hle := highestSubmodule_le hS h
  refine le_antisymm ?_ hle
  set L := (b.highestSubmodule k l).comap S.subtype with hL
  have hLs : (WeightRep.restrict hS).IsStable L :=
    { le_iSup := fun x hx => by
        have h1 : (x : List b.support →₀ k) ∈
            ⨆ μ, b.highestSubmodule k l ⊓ (b.coinduced k l).wt μ :=
          (isStable_highestSubmodule k b l).le_iSup hx
        have h2 : (⨆ μ, b.highestSubmodule k l ⊓ (b.coinduced k l).wt μ) ≤
            (⨆ μ, L ⊓ (WeightRep.restrict hS).wt μ).map S.subtype := iSup_le fun μ y hy =>
          ⟨⟨y, hle hy.1⟩, Submodule.mem_iSup_of_mem μ ⟨hy.1, hy.2⟩, rfl⟩
        obtain ⟨z, hz, hzx⟩ := h2 h1
        rwa [← show z = x from Subtype.ext hzx]
      e_mem := fun i x hx => (isStable_highestSubmodule k b l).e_mem i _ hx
      f_mem := fun i x hx => (isStable_highestSubmodule k b l).f_mem i _ hx }
  obtain ⟨U, hU, hc⟩ := (WeightRep.restrict hS).exists_isCompl_isStable hLs
  have hUbot : U = ⊥ := by
    by_contra hne
    obtain ⟨μ, x, hx, hxU, hx0⟩ := WeightRep.exists_singular hU hne
    have hxe : (x : List b.support →₀ k) =
        (x : List b.support →₀ k) [] • single [] 1 :=
      eq_smul_of_singular k b l fun i => congrArg Subtype.val (hx.e_eq_zero i)
    refine hx0 ((Submodule.mem_bot k).1 (hc.inf_eq_bot ▸ (⟨?_, hxU⟩ : x ∈ L ⊓ U)))
    rw [SetLike.mem_coe, hL, Submodule.mem_comap, Submodule.subtype_apply, hxe]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
  intro x hx
  have := hc.sup_eq_top
  rw [hUbot, sup_bot_eq] at this
  exact (this ▸ Submodule.mem_top : (⟨x, hx⟩ : S) ∈ L)

/-- For a dominant weight `l` the representation of highest weight `l` is irreducible. -/
theorem isSimple_highestSubmodule {l : X} (hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i l) :
    (WeightRep.restrict (isStable_highestSubmodule k b l)).IsSimple := by
  have := b.finiteDimensional_highestSubmodule k hl
  set L := WeightRep.restrict (isStable_highestSubmodule k b l)
  let v : b.highestSubmodule k l := ⟨single [] 1, Submodule.subset_span ⟨[], rfl⟩⟩
  have hv0 : v ≠ 0 := fun h => by
    simpa [v] using DFunLike.congr_fun (congrArg Subtype.val h) []
  have hgen : ∀ U : Submodule k (b.highestSubmodule k l), L.IsStable U → v ∈ U → U = ⊤ := by
    intro U hU hvU
    have hle : b.highestSubmodule k l ≤ U.map (b.highestSubmodule k l).subtype := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      induction x with
      | nil => exact ⟨v, hvU, rfl⟩
      | cons i x ih =>
        obtain ⟨y, hy, hyx⟩ := ih
        exact ⟨_, hU.f_mem i y hy, congrArg ((b.coinduced k l).f i) hyx⟩
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, hy, hyx⟩ := hle x.2
    rwa [← show y = x from Subtype.ext hyx]
  refine ⟨⟨v, 0, hv0⟩, fun S hS => or_iff_not_imp_left.2 fun hne => ?_⟩
  obtain ⟨μ, x, hx, hxS, hx0⟩ := WeightRep.exists_singular hS hne
  have hxv : (x : List b.support →₀ k) = (x : List b.support →₀ k) [] • single [] 1 :=
    eq_smul_of_singular k b l fun i => congrArg Subtype.val (hx.e_eq_zero i)
  have hc : (x : List b.support →₀ k) [] ≠ 0 := fun h =>
    hx0 (Subtype.ext (by rw [hxv, h, zero_smul]; rfl))
  refine hgen S hS ?_
  have hxe : x = (x : List b.support →₀ k) [] • v := Subtype.ext hxv
  have h := S.smul_mem ((x : List b.support →₀ k) [])⁻¹ hxS
  generalize (x : List b.support →₀ k) [] = r at hc hxe h
  rwa [hxe, inv_smul_smul₀ hc] at h

omit [CharZero k] [Fintype ι] [P.IsReduced] in
/-- The empty word is a singular vector of weight `l`. -/
theorem isSingular_highestSubmodule (l : X) :
    (WeightRep.restrict (isStable_highestSubmodule k b l)).IsSingular l
      ⟨single [] 1, Submodule.subset_span ⟨[], rfl⟩⟩ :=
  ⟨single_mem_supported k _ rfl, fun i => Subtype.ext
    (show (b.coinduced k l).e i (single [] 1) = 0 by ext w; simp [coinduced_e_apply])⟩

namespace WeightRep

variable {V W : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W]
  [Module k W] [FiniteDimensional k W] {ρ : WeightRep k b V} {σ : WeightRep k b W}

/-- A finite-dimensional representation in which `l` is a highest weight maps onto the
irreducible representation of highest weight `l`. -/
theorem range_toCoinduced {l : X} {c : V →ₗ[k] k} (hc : ∀ μ, μ ≠ l → ∀ x ∈ ρ.wt μ, c x = 0)
    (hf : ∀ i x, c (ρ.f i x) = 0) {v : V} (he : ∀ i, ρ.e i v = 0) (hcv : c v = 1) :
    LinearMap.range (ρ.toCoinduced c) = b.highestSubmodule k l ∧
      ρ.toCoinduced c v = single [] 1 := by
  have hv : ρ.toCoinduced c v = single [] 1 := Finsupp.ext fun w => by
    rw [toCoinduced_apply]
    cases w with
    | nil => simpa [raiseVec] using hcv
    | cons i w => simp [raiseVec, he i]
  exact ⟨eq_highestSubmodule (ρ.isHom_toCoinduced hc hf).isStable_range ⟨v, hv⟩, hv⟩

/-- A stable subspace is the image of a projection that is a map of representations. -/
theorem IsStable.exists_proj {S : Submodule k V} (hS : ρ.IsStable S) :
    ∃ p : V →ₗ[k] S, ρ.IsHom (restrict hS) p ∧ ∀ x : S, p x = x := by
  classical
  obtain ⟨T, hT, hc⟩ := ρ.exists_isCompl_isStable hS
  have hadd : ∀ x, (S.projectionOnto T hc x : V) + T.projectionOnto S hc.symm x = x :=
    Submodule.projection_add_projection_eq_self hc
  refine ⟨S.projectionOnto T hc, ⟨fun μ x hx => ?_, fun i x => ?_, fun i x => ?_⟩,
    fun x => Submodule.projectionOnto_apply_left hc x⟩
  · set a := S.projectionOnto T hc x
    have hca : ρ.component μ a ∈ S := ρ.component_mem_of_isStable hS μ a.2
    have h := congrArg (fun z => S.projectionOnto T hc (ρ.component μ z)) (hadd x)
    simp only [map_add, ρ.component_apply_of_mem μ hx] at h
    rw [show S.projectionOnto T hc (ρ.component μ a) = ⟨_, hca⟩ from
        Submodule.projectionOnto_apply_left hc ⟨_, hca⟩,
      Submodule.projectionOnto_apply_of_mem_right hc
        (ρ.component_mem_of_isStable hT μ (Submodule.coe_mem _)), add_zero] at h
    show (a : V) ∈ ρ.wt μ
    have h' : ρ.component μ a = (a : V) := congrArg Subtype.val h
    exact h' ▸ ρ.component_mem μ _
  · conv_lhs => rw [← hadd x, map_add, map_add,
      show S.projectionOnto T hc (ρ.e i (S.projectionOnto T hc x : V)) = ⟨_, hS.e_mem i _
        (Submodule.coe_mem _)⟩ from Submodule.projectionOnto_apply_left hc
          ⟨_, hS.e_mem i _ (Submodule.coe_mem _)⟩,
      Submodule.projectionOnto_apply_of_mem_right hc (hT.e_mem i _ (Submodule.coe_mem _)),
      add_zero]
    rfl
  · conv_lhs => rw [← hadd x, map_add, map_add,
      show S.projectionOnto T hc (ρ.f i (S.projectionOnto T hc x : V)) = ⟨_, hS.f_mem i _
        (Submodule.coe_mem _)⟩ from Submodule.projectionOnto_apply_left hc
          ⟨_, hS.f_mem i _ (Submodule.coe_mem _)⟩,
      Submodule.projectionOnto_apply_of_mem_right hc (hT.f_mem i _ (Submodule.coe_mem _)),
      add_zero]
    rfl

omit [CharZero k] in
/-- The coordinate on the singular line, extended by zero. -/
theorem exists_topForm (hρ : ρ.IsSimple) {l : X} {v : V}
    (hv : ρ.IsSingular l v) (hv0 : v ≠ 0) : ∃ c : V →ₗ[k] k, c v = 1 ∧
      (∀ μ, μ ≠ l → ∀ x ∈ ρ.wt μ, c x = 0) ∧ ∀ i x, c (ρ.f i x) = 0 := by
  classical
  obtain ⟨c₀, hc₀⟩ := Module.Projective.exists_dual_ne_zero k hv0
  refine ⟨(c₀ v)⁻¹ • c₀ ∘ₗ ρ.component l, ?_, fun μ hμ x hx => ?_, fun i => ?_⟩
  · simp [ρ.component_apply_of_mem l hv.mem, inv_mul_cancel₀ hc₀]
  · simp [ρ.component_apply_of_mem l hx, hμ]
  refine LinearMap.congr_fun (f := ((c₀ v)⁻¹ • c₀ ∘ₗ ρ.component l) ∘ₗ ρ.f i) (g := 0)
    (ρ.hom_ext fun μ x hx => ?_)
  by_cases hμ : μ - P.root i = l
  · have hbot : ρ.wt μ = ⊥ := by
      by_contra hne
      have hne' : μ ≠ l := fun h => P.ne_zero i (by
        rw [h] at hμ
        exact sub_eq_self.1 hμ)
      have h1 := hρ.height_lt hv hv0 hne hne'
      rw [← hμ] at h1
      simp only [height, map_sub, LinearMap.sub_apply, b.toLinearMap_root_twoRho_flip i.2] at h1
      omega
    simp [eq_zero_of_wt_eq_bot hbot hx]
  · simp [ρ.component_apply_of_mem l (ρ.f_mem i μ x hx), hμ]

/-- An irreducible representation is isomorphic to the one of its highest weight. -/
theorem IsSimple.exists_equiv_highest (hρ : ρ.IsSimple) {l : X} {v : V}
    (hv : ρ.IsSingular l v) (hv0 : v ≠ 0) :
    ∃ g : V ≃ₗ[k] b.highestSubmodule k l,
      ρ.IsHom (restrict (isStable_highestSubmodule k b l)) g ∧
        (g v : List b.support →₀ k) = single [] 1 := by
  obtain ⟨c, hcv, hc, hf⟩ := exists_topForm hρ hv hv0
  obtain ⟨hr, hg⟩ := range_toCoinduced hc hf hv.e_eq_zero hcv
  have hhom := ρ.isHom_toCoinduced hc hf
  have hinj : Injective (ρ.toCoinduced c) := LinearMap.ker_eq_bot.1 <|
    (hρ.eq_bot_or_eq_top _ hhom.isStable_ker).resolve_right fun htop => by
      have h0 : ρ.toCoinduced c v = 0 := LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
      rw [hg] at h0
      simpa using DFunLike.congr_fun h0 []
  refine ⟨(LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hr), ⟨?_, ?_, ?_⟩, hg⟩
  · exact fun μ x hx => hhom.wt_mem μ x hx
  · exact fun i x => Subtype.ext (hhom.map_e i x)
  · exact fun i x => Subtype.ext (hhom.map_f i x)

/-- **Irreducible representations with one highest weight are isomorphic.** -/
theorem IsSimple.exists_equiv (hρ : ρ.IsSimple) (hσ : σ.IsSimple) {l : X} {v : V} {x : W}
    (hv : ρ.IsSingular l v) (hv0 : v ≠ 0) (hx : σ.IsSingular l x) (hx0 : x ≠ 0) :
    ∃ g : V ≃ₗ[k] W, ρ.IsHom σ g := by
  obtain ⟨g₁, h₁, -⟩ := hρ.exists_equiv_highest hv hv0
  obtain ⟨g₂, h₂, -⟩ := hσ.exists_equiv_highest hx hx0
  exact ⟨g₁.trans g₂.symm, IsHom.comp ρ (IsHom.symm σ h₂) h₁⟩

end WeightRep

end RootPairing.Base
