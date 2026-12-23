import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorBraiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Shift
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Singular

/-!
# The sector on singular vectors

With tokens along `η` on both sides of `m` factors, the sector is embedded in the singular vectors
of `L ⊗ Z^{⊗n}`, `n = η.length + m + η.length`, from the products without tokens. An operator that
is the projection on the sector in path coordinates is a projection onto the image, the operators
of the singular algebra compress to all its endomorphisms, and the braidings at the middle factors
become those of the `m` factors.

## Main results

* `Canon.WeightRepresentation.Summands.exists_sector_singular`
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

open QuantumGroup

variable {Z : WeightRepresentation D.weightLattice q}

namespace Summands

variable {R : Type} (S : Summands Z R) (tok : I → R) {η : List I} {V : Set R} {m : ℕ}
  {col : Fin m → I → ℤ} {μ : I → ℤ}

/-- The sector without tokens has the weight `μ`. -/
theorem sector_nil_le : S.sector tok m [] V col μ ≤ (Z.tensorPower m).weightSpace μ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r, ν, u, -, -, hν, rfl⟩
  have h := S.powerVec_mem_sum (S.forall₂_between tok [] r ν u)
  rw [show (S.between tok [] (List.ofFn fun j =>
      (S.incl (r j)).toLinearMap (u j : (S.rep (r j)).space))).length = m by simp [between]] at h
  simpa [slots, List.map_ofFn, Function.comp_def, List.sum_ofFn, hν] using h

variable [Fintype R] (hD : D.IsFiniteType) (hq : ∀ j : ℕ, 0 < j → q ^ j ≠ 1)
  (horth : ∀ r s, r ≠ s → ∀ x, (S.proj r).toLinearMap ((S.incl s).toLinearMap x) = 0)
  (hsum : ∀ z, ∑ r, (S.incl r).toLinearMap ((S.proj r).toLinearMap z) = z)
  {L : WeightRepresentation D.weightLattice q} {l : I → ℤ} {v : L.space} {φ : L.space →ₗ[k] k}
  (h : IsHighest L l v φ)
  (hd : Z.IsDeep (η.length + m + η.length + 1) l)
  (hsh : ∀ j ≤ η.length + m + η.length, ∀ ν, (Z.tensorPower j).weightSpace ν ≠ ⊥ →
    Z.IsDeep (η.length + m + η.length + 1) (l + ν))
  {κ : (I → ℤ) → (I → ℤ) → kˣ} {c : Z.tensor Z ⟶ Z.tensor Z} (hc : IsRMatrixBraiding κ c)
  {J : ∀ j, Module.End k ((Z.tensorPower j).space ⊗[k] Z.space)}
  (hJ : ∀ j < η.length + m + η.length, IsFusion L (Z.tensorPower j) Z l φ (J j))
  {π : ∀ j, (I → ℤ) → (L.tensor (Z.tensorPower j) ⟶ L.tensor (Z.tensorPower j))}
  (hπ : IsPrefixIdempotent π l (η.length + m + η.length))
  (htok : ∀ i, S.wt (tok i) i = 1)
  (hη : μ + (η.map D.weightLattice.root).sum = ∑ j, col j)

include hD hq horth hsum h hd hsh hc hJ hπ htok hη

/-- The sector inside the singular vectors: an embedding, onto whose image the operators of the
sector projection project, all endomorphisms of the image, and the braidings of the middle
factors. -/
theorem exists_sector_singular :
    ∃ (Ψ : S.sector tok m [] V col μ →ₗ[k]
        (L.tensor (Z.tensorPower (η.length + m + η.length))).space),
      Function.Injective Ψ ∧
      (∀ y, Ψ y ∈ singular (L.tensor (Z.tensorPower (η.length + m + η.length)))
        (l + ((η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum))) ∧
      (∀ (E : (L.tensor (Z.tensorPower (η.length + m + η.length))).space →
          (L.tensor (Z.tensorPower (η.length + m + η.length))).space),
        (∀ x ∈ (Z.tensorPower (η.length + m + η.length)).weightSpace
            ((η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum),
          ∀ s ∈ singular (L.tensor (Z.tensorPower (η.length + m + η.length)))
            (l + ((η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum)),
            slice (Z.tensorPower (η.length + m + η.length)) φ s =
                pathMap J (η.length + m + η.length) x →
              E s ∈ singular (L.tensor (Z.tensorPower (η.length + m + η.length)))
                  (l + ((η.map fun i => S.wt (tok i)).sum + μ +
                    (η.map fun i => S.wt (tok i)).sum)) ∧
                slice (Z.tensorPower (η.length + m + η.length)) φ (E s) =
                  pathMap J (η.length + m + η.length) (S.sectorProjection tok
                    (η.length + m + η.length) η V col μ x)) →
        (∀ s ∈ singular (L.tensor (Z.tensorPower (η.length + m + η.length)))
          (l + ((η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum)),
            E s ∈ LinearMap.range Ψ) ∧ ∀ y, E (Ψ y) = Ψ y) ∧
      (∀ f : Module.End k (S.sector tok m [] V col μ),
        ∃ A ∈ singularAlgebra π c (η.length + m + η.length), ∀ y, A (Ψ y) = Ψ (f y)) ∧
      ∀ (i : ℕ) (hi : i + 1 < m) (hi' : η.length + i + 1 < η.length + m + η.length) (y),
        (tensorHom (𝟙 L) (powerPair c (η.length + m + η.length) (η.length + i) hi')).toLinearMap
            (Ψ y) =
          Ψ ⟨(powerPair c m i hi).toLinearMap y, S.powerPair_mem_sector tok hc hi y.2⟩ := by
  classical
  have := hD.1
  set e := η.length
  set n := e + m + e
  set ξ := (η.map fun i => S.wt (tok i)).sum
  set tops := η.map fun i => S.topVec (tok i)
  have hdn := hd.mono (show n ≤ n + 1 by omega)
  -- the product of the tokens
  have htopsfit : List.Forall₂ S.Fits tops (η.map fun i => (tok i, S.wt (tok i))) :=
    List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun i _ => S.fits_incl (S.isHighest (tok i)).mem))
  have hlt : tops.length = e := by simp [tops, e]
  set T₀ := powerVec Z e tops
  have hT : T₀ ∈ (Z.tensorPower e).weightSpace ξ := by
    have := S.powerVec_mem_sum htopsfit
    rw [hlt, List.map_map] at this
    exact this
  have htop0 : ∀ x ∈ tops, x ≠ 0 := by
    intro x hx e0
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    have h1 := (S.isHighest (tok i)).apply_self
    rw [S.incl_injective (tok i) (e0.trans (map_zero _).symm), map_zero] at h1
    exact zero_ne_one h1
  have hinj₂ := powerAppend_powerVec_injective (Z := Z) (e := e + m) (j := e) tops hlt htop0
  have hT0 : T₀ ≠ 0 := by
    intro e0
    have key : ∀ {j} (xs : List Z.space), xs.length = j → (∀ x ∈ xs, x ≠ 0) →
        powerVec Z j xs ≠ 0 := by
      intro j xs hj hne hzero
      have := @powerAppend_powerVec_injective I D k _ q Z 0 j xs hj hne
        (show k from 1 : (Z.tensorPower 0).space) 0
        ((congrArg _ hzero).trans ((map_zero _).trans
          (LinearMap.congr_fun (map_zero (powerAppend Z 0 j)) _).symm))
      exact one_ne_zero (α := k) this
    exact key tops hlt htop0 e0
  have hξ : (Z.tensorPower e).weightSpace ξ ≠ ⊥ :=
    (Submodule.ne_bot_iff _).2 ⟨T₀, hT, hT0⟩
  -- coordinates from the shifted weight
  obtain ⟨L', v', φ', h'⟩ := exists_isHighest (q := q) hD hq
    ((hd.step e (by omega)).isDominant ξ hξ)
  have hd' := hsh e (by omega) ξ hξ
  choose J' hJ' using fun j : ℕ => show ∃ J₁, j < n → IsFusion L' (Z.tensorPower j) Z (l + ξ) φ' J₁
    from if hj : j < n then (h'.exists_isFusion hD hq (hd'.step j (by omega))).imp fun _ h _ => h
      else ⟨0, fun h => absurd h hj⟩
  have hd'n := hd'.mono (show n ≤ n + 1 by omega)
  obtain ⟨f₀, hf₀⟩ := (h.bijective_lead hD (hd.step e (by omega)).isBig_fst h').2
    (pathMap J e T₀) (IsDeep.pathMap_mem J hD hq h hdn hJ (by omega) T₀ hT)
  have hb' := IsDeep.pathMap_bijective J' hD hq h' hd'n hJ' (m := m) (by omega)
  let P := (LinearEquiv.ofBijective (pathMap J' m) hb').symm
  have hPap : ∀ y, pathMap J' m (P y) = y :=
    fun y => (LinearEquiv.ofBijective (pathMap J' m) hb').apply_symm_apply y
  have hPsec : ∀ y ∈ S.sector tok m [] V col μ, P y ∈ S.sector tok m [] V col μ := by
    intro y hy
    have := (Z.tensorPower m).finite
    have hmem : ∀ x ∈ S.sector tok m [] V col μ, pathMap J' m x ∈ S.sector tok m [] V col μ :=
      fun x hx => S.pathMap_mem_sector tok hD hq horth hsum h' hd'n hJ' (by omega) hx
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective
      (f := (pathMap J' m).restrict hmem)).1
        (fun a b e => Subtype.ext (hb'.1 (congrArg Subtype.val e))) ⟨y, hy⟩
    obtain rfl : pathMap J' m (x : (Z.tensorPower m).space) = y := congrArg Subtype.val hx
    rw [show P (pathMap J' m (x : (Z.tensorPower m).space)) = x from
      LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective (pathMap J' m) hb') _]
    exact x.2
  let pre : (Z.tensorPower m).space →ₗ[k] (Z.tensorPower n).space :=
    (powerAppend Z (e + m) e).flip T₀ ∘ₗ powerAppend Z e m T₀
  let Θ : (Z.tensorPower m).space →ₗ[k] (Z.tensorPower n).space := pre ∘ₗ P.toLinearMap
  have hpre : ∀ x ∈ (Z.tensorPower m).weightSpace μ,
      pre x ∈ (Z.tensorPower n).weightSpace (ξ + μ + ξ) := fun x hx =>
    powerAppend_mem (powerAppend_mem hT x hx) T₀ hT
  have hprevec : ∀ xs : List Z.space, xs.length = m →
      pre (powerVec Z m xs) = powerVec Z n (S.between tok η xs) := fun xs hxs => by
    change powerAppend Z (e + m) e (powerAppend Z e m T₀ (powerVec Z m xs)) T₀ = _
    rw [powerAppend_powerVec tops xs hxs, powerAppend_powerVec _ tops hlt]
    rfl
  have hsec : S.sector tok n η V col μ = (S.sector tok m [] V col μ).map pre := by
    rw [sector, sector, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨r, ν, u, h₁, h₂, h₃, rfl⟩
      exact ⟨_, ⟨r, ν, u, h₁, h₂, h₃, rfl⟩, by
        rw [hprevec _ (by simp [between])]; simp [between]⟩
    · rintro ⟨_, ⟨r, ν, u, h₁, h₂, h₃, rfl⟩, rfl⟩
      exact ⟨r, ν, u, h₁, h₂, h₃, by rw [hprevec _ (by simp [between])]; simp [between]⟩
  have hpinj : Function.Injective pre := fun a b hab =>
    powerAppend_injective hT0 m (hinj₂ hab)
  have hwtsec := S.sector_nil_le tok (V := V) (col := col) (μ := μ)
  -- the embedding
  set equ := h.singularEquiv hD (hd.step n (by omega)).isBig_fst (ξ + μ + ξ)
  let Ψ₀ : S.sector tok m [] V col μ →ₗ[k] (Z.tensorPower n).weightSpace (ξ + μ + ξ) :=
    LinearMap.codRestrict _ (pathMap J n ∘ₗ Θ ∘ₗ Submodule.subtype _) fun y =>
      IsDeep.pathMap_mem J hD hq h hdn hJ le_rfl _ (hpre _ (hwtsec (hPsec _ y.2)))
  let Ψ := (singular (L.tensor (Z.tensorPower n)) (l + (ξ + μ + ξ))).subtype ∘ₗ
    equ.symm.toLinearMap ∘ₗ Ψ₀
  have hΨ : ∀ y, Ψ y ∈ singular (L.tensor (Z.tensorPower n)) (l + (ξ + μ + ξ)) :=
    fun y => Subtype.prop _
  have hslice : ∀ y : S.sector tok m [] V col μ,
      slice (Z.tensorPower n) φ (Ψ y) = pathMap J n (Θ y) := fun y =>
    (congrArg Subtype.val (equ.apply_symm_apply (Ψ₀ y)) :)
  have huniq : ∀ s ∈ singular (L.tensor (Z.tensorPower n)) (l + (ξ + μ + ξ)),
      ∀ y : S.sector tok m [] V col μ,
        slice (Z.tensorPower n) φ s = pathMap J n (Θ y) → s = Ψ y := fun s hs y es =>
    h.eq_of_lead (mem_singular.1 hs).2 (mem_singular.1 (hΨ y)).2 (es.trans (hslice y).symm)
  have hΘmem : ∀ y : S.sector tok m [] V col μ, Θ y ∈ S.sector tok n η V col μ := fun y => by
    rw [hsec]; exact ⟨_, hPsec _ y.2, rfl⟩
  refine ⟨Ψ, fun a b hab => Subtype.ext (P.injective (hpinj
    ((IsDeep.pathMap_bijective J hD hq h hdn hJ le_rfl).1
      ((hslice a).symm.trans ((congrArg _ hab).trans (hslice b)))))), hΨ, ?_, fun f => ?_, ?_⟩
  · -- the idempotent
    intro E hEa
    have hr := S.range_sectorProjection tok (V := V) (col := col) (μ := μ)
      (show n = η.length + (m + η.length) by omega) hD horth hsum
    refine ⟨fun s hs => ?_, fun y => ?_⟩
    · obtain ⟨x, hx⟩ := (IsDeep.pathMap_bijective J hD hq h hdn hJ le_rfl).2
        (slice (Z.tensorPower n) φ s)
      have hxw := IsDeep.mem_weightSpace_of_pathMap_mem hD hq h hdn hJ le_rfl
        (hx ▸ h.lead_mem (mem_singular.1 hs).1)
      obtain ⟨hEs, hEe⟩ := hEa x hxw s hs hx.symm
      obtain ⟨z, hz, ez⟩ : S.sectorProjection tok n η V col μ x ∈
          (S.sector tok m [] V col μ).map pre := hsec ▸ hr ▸ LinearMap.mem_range_self _ x
      refine ⟨⟨pathMap J' m z, S.pathMap_mem_sector tok hD hq horth hsum h' hd'n hJ' (by omega) hz⟩,
        (huniq _ hEs _ (hEe.trans ?_)).symm⟩
      rw [← ez]
      exact congrArg (pathMap J n) (congrArg pre (LinearEquiv.symm_apply_apply _ z).symm)
    · obtain ⟨hEs, hEe⟩ := hEa (Θ y) (hpre _ (hwtsec (hPsec _ y.2))) _ (hΨ y) (hslice y)
      refine huniq _ hEs y (hEe.trans ?_)
      rw [S.sectorProjection_apply_of_mem tok (show n = η.length + (m + η.length) by omega) horth
        (hΘmem y)]
  · -- all endomorphisms
    let θ : S.sector tok m [] V col μ →ₗ[k] S.sector tok n η V col μ :=
      LinearMap.codRestrict _ (Θ ∘ₗ Submodule.subtype _) hΘmem
    have hθ : Function.Bijective θ := by
      refine ⟨fun a b hab => Subtype.ext (P.injective (hpinj (congrArg Subtype.val hab))),
        fun x => ?_⟩
      obtain ⟨z, hz, ez⟩ : (x : (Z.tensorPower n).space) ∈
          (S.sector tok m [] V col μ).map pre := hsec ▸ x.2
      exact ⟨⟨pathMap J' m z,
          S.pathMap_mem_sector tok hD hq horth hsum h' hd'n hJ' (by omega) hz⟩,
        Subtype.ext ((congrArg pre (LinearEquiv.symm_apply_apply _ z)).trans ez)⟩
    let θe := LinearEquiv.ofBijective θ hθ
    have hn' : n = η.length + (m + η.length) := by omega
    let g : Module.End k (Z.tensorPower n).space :=
      (S.sector tok n η V col μ).subtype ∘ₗ θe.toLinearMap ∘ₗ f ∘ₗ θe.symm.toLinearMap ∘ₗ
        LinearMap.codRestrict _ (S.sectorProjection tok n η V col μ)
          (fun x => S.range_sectorProjection tok hn' hD horth hsum ▸ LinearMap.mem_range_self _ x)
    obtain ⟨a, ha, hag⟩ := S.exists_forall_eq_on_sector tok horth hD hq h hdn hc hJ htok hη hn' g
      (fun x _ => Subtype.prop _)
    obtain ⟨A, hA, hAa⟩ := IsDeep.exists_mem_singularAlgebra π hD hq h hdn hJ hπ ha
    refine ⟨A, hA, fun y => ?_⟩
    obtain ⟨-, hAs, hAe⟩ := hAa _ (Θ y) (hpre _ (hwtsec (hPsec _ y.2))) _ (hΨ y) (hslice y)
    refine huniq _ hAs _ (hAe.trans ?_)
    rw [hag _ (hΘmem y)]
    refine congrArg (pathMap J n) ?_
    change (θe (f (θe.symm _)) : (Z.tensorPower n).space) = Θ (f y)
    refine (congrArg (fun z => (θe (f (θe.symm z)) : (Z.tensorPower n).space))
      (show _ = θe y from Subtype.ext
        (S.sectorProjection_apply_of_mem tok hn' horth (hΘmem y)))).trans ?_
    simp only [LinearEquiv.symm_apply_apply]
    rfl
  · -- the braidings
    intro i hi hi' y
    set y' : S.sector tok m [] V col μ :=
      ⟨(powerPair c m i hi).toLinearMap y, S.powerPair_mem_sector tok hc hi y.2⟩ with hy'
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [show y' = 0 from Subtype.ext (map_zero _), map_zero, map_zero]
    have hν : (Z.tensorPower (e + m)).weightSpace (ξ + μ) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨_, powerAppend_mem hT _ (hwtsec (hPsec _ y.2)), fun e0 =>
        hy0 (Subtype.ext (P.injective ((powerAppend_injective hT0 m
          (e0.trans (map_zero _).symm)).trans (map_zero P).symm)))⟩
    obtain ⟨L₂, v₂, φ₂, h₂⟩ := exists_isHighest (q := q) hD hq
      ((hd.step (e + m) (by omega)).isDominant _ hν)
    have hd₂ := (hsh (e + m) (by omega) _ hν).mono (show n ≤ n + 1 by omega)
    choose J₂ hJ₂ using fun j : ℕ => show ∃ J₁, j < n →
        IsFusion L₂ (Z.tensorPower j) Z (l + (ξ + μ)) φ₂ J₁ from
      if hj : j < n then (h₂.exists_isFusion hD hq (hd₂.step j hj)).imp fun _ h _ => h
        else ⟨0, fun h => absurd h hj⟩
    obtain ⟨s₁, hs₁, es₁⟩ := h'.exists_singular hD (hd'.step m (by omega)).isBig_fst
      (hwtsec y.2)
    obtain ⟨f₂, hf₂⟩ := h₂.desc (L.tensor (Z.tensorPower (e + m)))
      ((powerShift f₀ m).toLinearMap s₁)
      (by rw [← add_assoc]; exact (mem_singular.1 (map_singular (powerShift f₀ m) hs₁)).1)
      (mem_singular.1 (map_singular (powerShift f₀ m) hs₁)).2
    obtain ⟨t, ht, et⟩ := h₂.exists_singular hD (μ := ξ)
      (hsh (e + m) (by omega) _ hν |>.step e (by omega)).isBig_fst
      (IsDeep.pathMap_mem J₂ hD hq h₂ hd₂ hJ₂ (by omega) T₀ hT)
    have push : ∀ (z : S.sector tok m [] V col μ)
        (g : L₂ ⟶ L.tensor (Z.tensorPower (e + m))) (s : (L'.tensor (Z.tensorPower m)).space),
        s ∈ singular (L'.tensor (Z.tensorPower m)) (l + ξ + μ) →
        slice (Z.tensorPower m) φ' s = (z : (Z.tensorPower m).space) →
        g.toLinearMap v₂ = (powerShift f₀ m).toLinearMap s →
          (powerShift g e).toLinearMap t = Ψ z := by
      intro z g s hs es hg
      refine huniq _ (by rw [← add_assoc]; exact map_singular (powerShift g e) ht) z ?_
      have hgs : slice (Z.tensorPower (e + m)) φ (g.toLinearMap v₂) =
          pathMap J (e + m) (powerAppend Z e m T₀ (P z)) := by
        rw [hg]
        exact IsDeep.slice_powerShift f₀ hD hq h hJ h' hd'n hJ' hT hf₀ m (by omega) (by omega) μ
          (P z) (hwtsec (hPsec _ z.2)) s hs (es.trans (hPap _).symm)
      exact IsDeep.slice_powerShift g hD hq h hJ h₂ hd₂ hJ₂
        (powerAppend_mem hT _ (hwtsec (hPsec _ z.2))) hgs e (by omega) (by omega) ξ T₀ hT t ht et
    have hs₂ := map_singular (tensorHom (𝟙 L') (powerPair c m i hi)) hs₁
    rw [← push y f₂ s₁ hs₁ es₁ hf₂, ← push y' (f₂ ≫ tensorHom (𝟙 L)
      (powerPair c (e + m) (e + i) (by omega))) _ hs₂
      ((slice_lTensor φ' (powerPair c m i hi).toLinearMap s₁).trans (congrArg _ es₁))
      (by
        rw [comp_toLinearMap, LinearMap.comp_apply, hf₂]
        exact powerShift_pair f₀ c m i hi (by omega) s₁)]
    exact powerShift_comp_pair f₂ c (by omega) e hi' t

end Summands

end WeightRepresentation

end Canon
