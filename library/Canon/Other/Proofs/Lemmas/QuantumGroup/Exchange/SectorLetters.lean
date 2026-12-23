import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorSingular
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.SectorWord
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Specialise

/-!
# The sector in letters

On the singular vectors of one weight of `L ⊗ Z^{⊗N}` the letters take their values in morphisms:
the exchanges at neighbouring factors, given morphisms at single factors, and any morphism as the
loop. When the prefix words are the extended prefix idempotents and the morphisms at single
factors span all endomorphisms of `Z`, the value of the sector word is a projection onto the
embedded sector, and every endomorphism of the sector is the value of a word.

## Main definitions

* `Canon.WeightRepresentation.singularPair`, `singularPlace`: the values of the letters.

## Main results

* `Canon.WeightRepresentation.Summands.exists_sector_letters`
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

variable {Z L : WeightRepresentation D.weightLattice q}

variable (L) in
/-- The exchange at the factors `i`, `i + 1` of `Z^{⊗N}` on singular vectors, `1` out of range. -/
def singularPair (c : Z.tensor Z ⟶ Z.tensor Z) (N : ℕ) (ν : I → ℤ) (i : ℕ) :
    Module.End k (singular (L.tensor (Z.tensorPower N)) ν) :=
  if h : i + 1 < N then singularMap (tensorHom (𝟙 L) (powerPair c N i h)) ν else 1

variable (L) in
/-- A morphism at the factor `j` of `Z^{⊗N}` on singular vectors, `1` out of range. -/
def singularPlace (g : Z ⟶ Z) (N : ℕ) (ν : I → ℤ) (j : ℕ) :
    Module.End k (singular (L.tensor (Z.tensorPower N)) ν) :=
  if h : j < N then singularMap (tensorHom (𝟙 L) (powerSingle g N j h)) ν else 1

/-- A morphism at one factor depends linearly on it. -/
theorem powerSingle_linear (a b : Z ⟶ Z) (t : k) : ∀ (N i : ℕ) (h : i < N),
    (powerSingle (t • a + b) N i h).toLinearMap =
      t • (powerSingle a N i h).toLinearMap + (powerSingle b N i h).toLinearMap
  | N + 1, i, h => by
    rcases eq_or_ne i N with rfl | e
    · have hd : ∀ f : Z ⟶ Z, powerSingle f (i + 1) i h = tensorHom (𝟙 (Z.tensorPower i)) f :=
        fun f => dif_pos rfl
      simp only [hd]
      exact TensorProduct.ext' fun p z => by
        change p ⊗ₜ[k] (t • a.toLinearMap z + b.toLinearMap z) =
          t • (p ⊗ₜ[k] a.toLinearMap z) + p ⊗ₜ[k] b.toLinearMap z
        rw [TensorProduct.tmul_add, TensorProduct.tmul_smul]
    · have hd : ∀ f : Z ⟶ Z, powerSingle f (N + 1) i h =
          tensorHom (powerSingle f N i (by omega)) (𝟙 Z) := fun f => dif_neg e
      simp only [hd]
      refine TensorProduct.ext' fun p z => ?_
      change (powerSingle (t • a + b) N i (by omega)).toLinearMap p ⊗ₜ[k] z =
        t • ((powerSingle a N i (by omega)).toLinearMap p ⊗ₜ[k] z) +
          (powerSingle b N i (by omega)).toLinearMap p ⊗ₜ[k] z
      rw [powerSingle_linear a b t N i (by omega), LinearMap.add_apply, LinearMap.smul_apply,
        TensorProduct.add_tmul, TensorProduct.smul_tmul']

/-- A word with prefixes and colours in a subalgebra lies there. -/
theorem sectorWord_mem {A : Type*} [Ring A] [Algebra k A] (P : Subalgebra k A) {R : Type}
    [Fintype R] {pfx : ℕ → (I → ℤ) → A} {col : R → ℕ → A} {wt : R → I → ℤ} {tok : I → R}
    {η : List I} {V : Set R} {m : ℕ} {colours : Fin m → I → ℤ} {μ : I → ℤ}
    (hp : ∀ j ≤ η.length + m + η.length, ∀ ν, pfx j ν ∈ P)
    (hc : ∀ r, ∀ j < η.length + m + η.length, col r j ∈ P) :
    sectorWord pfx col wt tok η V colours μ ∈ P := by
  have hslot : ∀ σ : List (R × Option (I → ℤ)), σ.length ≤ η.length + m + η.length →
      slotWord pfx col σ ∈ P := by
    intro σ
    induction σ with
    | nil => exact fun _ => one_mem P
    | cons p σ ih =>
      obtain ⟨r, o⟩ := p
      intro hlen
      simp only [List.length_cons] at hlen
      refine mul_mem (mul_mem ?_ (hc r _ (by omega))) (ih (by omega))
      cases o with
      | none => exact one_mem P
      | some ν => exact hp _ (by omega) ν
  exact mul_mem (hp _ (by omega) _)
    (sum_mem fun r _ => hslot _ (by simp [Summands.length_cumulate]; omega))

namespace Summands

variable {R : Type} (S : Summands Z R) (tok : I → R) {η : List I} {V : Set R} {m : ℕ}
  {col : Fin m → I → ℤ} {μ : I → ℤ}

variable [Fintype R] (hD : D.IsFiniteType) (hq : ∀ j : ℕ, 0 < j → q ^ j ≠ 1)
  (horth : ∀ r s, r ≠ s → ∀ x, (S.proj r).toLinearMap ((S.incl s).toLinearMap x) = 0)
  (hsum : ∀ z, ∑ r, (S.incl r).toLinearMap ((S.proj r).toLinearMap z) = z)
  {l : I → ℤ} {v : L.space} {φ : L.space →ₗ[k] k} (h : IsHighest L l v φ)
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
  {ν₀ : I → ℤ}
  (hν₀ : ν₀ = l + ((η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum))
  (lp : Module.End k (singular (L.tensor (Z.tensorPower (η.length + m + η.length))) ν₀))
  {U : Type} {g : U → (Z ⟶ Z)} {d : R → U} (hgd : ∀ r, g (d r) = S.proj r ≫ S.incl r)
  (hg : ∀ f : Z ⟶ Z, f ∈ Submodule.span k (Set.range g))
  {sL : ℕ → Finset (I → ℤ)} {θ : ∀ j, (Fin j → R) → (I → ℤ) → k}
  (hword : ∀ j ≤ η.length + m + η.length, ∀ ν,
    prefixWord sL θ lp (singularPair L c (η.length + m + η.length) ν₀)
        (fun r i => singularPlace L (g (d r)) (η.length + m + η.length) ν₀ i) j ν =
      singularMap (prefixLift π j ν (η.length + m + η.length)) ν₀)

include hD hq horth hsum h hd hsh hc hJ hπ htok hη hν₀ hgd hg hword

/-- The sector in letters: the value of the sector word projects onto an embedded copy of the
sector without tokens, every endomorphism of which is the value of a word, and the exchanges of
the middle places act as those of its factors. -/
theorem exists_sector_letters :
    ∃ (Ψ : S.sector tok m [] V col μ →ₗ[k]
        singular (L.tensor (Z.tensorPower (η.length + m + η.length))) ν₀),
      Function.Injective Ψ ∧
      IsIdempotentElem (FreeAlgebra.lift k (TwistLetter.value (N := η.length + m + η.length) lp
          (singularPair L c (η.length + m + η.length) ν₀)
          (fun u => singularPlace L (g u) (η.length + m + η.length) ν₀))
        (sectorWord
          (prefixWord sL θ (FreeAlgebra.ι k TwistLetter.loop)
            (TwistLetter.freePair k (η.length + m + η.length) U)
            (fun r j => TwistLetter.freePlace k (η.length + m + η.length) (d r) j))
          (fun r j => TwistLetter.freePlace k (η.length + m + η.length) (d r) j)
          S.wt tok η V col μ)) ∧
      LinearMap.range Ψ =
        LinearMap.range (FreeAlgebra.lift k (TwistLetter.value (N := η.length + m + η.length) lp
          (singularPair L c (η.length + m + η.length) ν₀)
          (fun u => singularPlace L (g u) (η.length + m + η.length) ν₀))
        (sectorWord
          (prefixWord sL θ (FreeAlgebra.ι k TwistLetter.loop)
            (TwistLetter.freePair k (η.length + m + η.length) U)
            (fun r j => TwistLetter.freePlace k (η.length + m + η.length) (d r) j))
          (fun r j => TwistLetter.freePlace k (η.length + m + η.length) (d r) j)
          S.wt tok η V col μ)) ∧
      (∀ f : Module.End k (S.sector tok m [] V col μ),
        ∃ w, ∀ y, FreeAlgebra.lift k (TwistLetter.value (N := η.length + m + η.length) lp
          (singularPair L c (η.length + m + η.length) ν₀)
          (fun u => singularPlace L (g u) (η.length + m + η.length) ν₀)) w (Ψ y) = Ψ (f y)) ∧
      ∀ (i : ℕ) (hi : i + 1 < m) (hi' : η.length + i < η.length + m + η.length - 1) (y),
        FreeAlgebra.lift k (TwistLetter.value (N := η.length + m + η.length) lp
            (singularPair L c (η.length + m + η.length) ν₀)
            (fun u => singularPlace L (g u) (η.length + m + η.length) ν₀))
          (FreeAlgebra.ι k (TwistLetter.pair ⟨η.length + i, hi'⟩)) (Ψ y) =
        Ψ ⟨(powerPair c m i hi).toLinearMap y, S.powerPair_mem_sector tok hc hi y.2⟩ := by
  classical
  subst hν₀
  obtain ⟨Ψ₀, hinj, hmem, hproj, hfull, hbraid⟩ :=
    S.exists_sector_singular tok hD hq horth hsum h hd hsh hc hJ hπ htok hη (V := V)
  let N := η.length + m + η.length
  let τ := (η.map fun i => S.wt (tok i)).sum + μ + (η.map fun i => S.wt (tok i)).sum
  set val := FreeAlgebra.lift k (TwistLetter.value (N := N) lp (singularPair L c N (l + τ))
    (fun u => singularPlace L (g u) N (l + τ)))
  have hdn := hd.mono (show N ≤ N + 1 by omega)
  let Ψ := LinearMap.codRestrict (singular (L.tensor (Z.tensorPower N)) (l + τ)) Ψ₀ hmem
  have hpair : ∀ i, N - 1 ≤ i → singularPair L c N (l + τ) i = 1 := fun i hi => dif_neg (by omega)
  have hplace : ∀ u j, N ≤ j → singularPlace L (g u) N (l + τ) j = 1 :=
    fun u j hj => dif_neg (by omega)
  -- operators that are given in path coordinates
  let P : Subalgebra k (Module.End k (Z.tensorPower N).space ×
      Module.End k (singular (L.tensor (Z.tensorPower N)) (l + τ))) :=
    { carrier := {aA | ∀ x ∈ (Z.tensorPower N).weightSpace τ,
        ∀ s : singular (L.tensor (Z.tensorPower N)) (l + τ),
          slice (Z.tensorPower N) φ (s : (L.tensor (Z.tensorPower N)).space) = pathMap J N x →
            aA.1 x ∈ (Z.tensorPower N).weightSpace τ ∧
              slice (Z.tensorPower N) φ (aA.2 s : (L.tensor (Z.tensorPower N)).space) =
                pathMap J N (aA.1 x)}
      mul_mem' := fun {p p'} hp hp' x hx s e => by
        obtain ⟨h₁, h₂⟩ := hp' x hx s e
        exact hp _ h₁ _ h₂
      add_mem' := fun {p p'} hp hp' x hx s e => by
        obtain ⟨h₁, h₂⟩ := hp x hx s e
        obtain ⟨h₃, h₄⟩ := hp' x hx s e
        exact ⟨add_mem h₁ h₃, by simp [h₂, h₄]⟩
      algebraMap_mem' := fun t x hx s e =>
        ⟨Submodule.smul_mem _ t hx, by simp [Module.algebraMap_end_apply, e]⟩ }
  have key : ∀ (f : L.tensor (Z.tensorPower N) ⟶ L.tensor (Z.tensorPower N))
      (a : Module.End k (Z.tensorPower N).space),
      (∀ x ∈ (Z.tensorPower N).weightSpace τ, ∀ s ∈ singular (L.tensor (Z.tensorPower N)) (l + τ),
        slice (Z.tensorPower N) φ s = pathMap J N x →
          slice (Z.tensorPower N) φ (f.toLinearMap s) = pathMap J N (a x)) →
        (a, singularMap f (l + τ)) ∈ P := fun f a hf x hx s e =>
    ⟨IsDeep.mem_weightSpace_of_pathMap_mem hD hq h hdn hJ le_rfl
      (hf x hx s s.2 e ▸ h.lead_mem (mem_singular.1 (map_singular f s.2)).1), hf x hx s s.2 e⟩
  let place : R → ℕ → Module.End k (Z.tensorPower N).space := fun r j =>
    if hj : j < N then (powerSingle (S.proj r ≫ S.incl r) N j hj).toLinearMap else 1
  have hpfxP : ∀ j ≤ N, ∀ ν,
      (prefixProj Z j ν N, prefixWord sL θ lp (singularPair L c N (l + τ))
        (fun r i => singularPlace L (g (d r)) N (l + τ) i) j ν) ∈ P := fun j hj ν => by
    rw [hword j hj ν]
    exact key _ _ fun x hx s hs e =>
      IsDeep.slice_prefixLift π hD hq h hdn hJ hπ j ν N hj le_rfl τ x hx s hs e
  have hcolP : ∀ r, ∀ j < N, (place r j, singularPlace L (g (d r)) N (l + τ) j) ∈ P := by
    intro r j hj
    simp only [place, singularPlace, dif_pos hj, hgd]
    refine key _ _ fun x _ s _ e => ?_
    refine (slice_lTensor φ (powerSingle (S.proj r ≫ S.incl r) N j hj).toLinearMap s).trans ?_
    rw [e]
    exact IsDeep.pathMap_powerSingle J hD hq h hdn hJ _ le_rfl j hj x
  have hEP := sectorWord_mem P
    (pfx := fun j ν => (prefixProj Z j ν N, prefixWord sL θ lp (singularPair L c N (l + τ))
      (fun r i => singularPlace L (g (d r)) N (l + τ) i) j ν))
    (col := fun r j => (place r j, singularPlace L (g (d r)) N (l + τ) j))
    (wt := S.wt) (tok := tok) (V := V) (colours := col) (μ := μ) hpfxP hcolP
  set e₂ := sectorWord (prefixWord sL θ (FreeAlgebra.ι k TwistLetter.loop)
      (TwistLetter.freePair k N U) (fun r j => TwistLetter.freePlace k N (d r) j))
    (fun r j => TwistLetter.freePlace k N (d r) j) S.wt tok η V col μ
  have hpathE : ∀ x ∈ (Z.tensorPower N).weightSpace τ,
      ∀ s : singular (L.tensor (Z.tensorPower N)) (l + τ),
        slice (Z.tensorPower N) φ (s : (L.tensor (Z.tensorPower N)).space) = pathMap J N x →
          slice (Z.tensorPower N) φ (val e₂ s : (L.tensor (Z.tensorPower N)).space) =
            pathMap J N (S.sectorProjection tok N η V col μ x) := fun x hx s e => by
    have h₂ := (hEP x hx s e).2
    have hval : val e₂ = sectorWord (prefixWord sL θ lp (singularPair L c N (l + τ))
        (fun r i => singularPlace L (g (d r)) N (l + τ) i))
        (fun r j => singularPlace L (g (d r)) N (l + τ) j) S.wt tok η V col μ := by
      simp only [e₂, val, map_sectorWord, lift_prefixWord hpair hplace,
        TwistLetter.lift_freePlace hplace]
    rw [hval, S.sectorProjection_eq_sectorWord]
    have hsnd := map_sectorWord (AlgHom.snd k (Module.End k (Z.tensorPower N).space)
        (Module.End k (singular (L.tensor (Z.tensorPower N)) (l + τ))))
      (fun j ν => (prefixProj Z j ν N, prefixWord sL θ lp (singularPair L c N (l + τ))
        (fun r i => singularPlace L (g (d r)) N (l + τ) i) j ν))
      (fun r j => (place r j, singularPlace L (g (d r)) N (l + τ) j)) S.wt tok η V col μ
    have hfst := map_sectorWord (AlgHom.fst k (Module.End k (Z.tensorPower N).space)
        (Module.End k (singular (L.tensor (Z.tensorPower N)) (l + τ))))
      (fun j ν => (prefixProj Z j ν N, prefixWord sL θ lp (singularPair L c N (l + τ))
        (fun r i => singularPlace L (g (d r)) N (l + τ) i) j ν))
      (fun r j => (place r j, singularPlace L (g (d r)) N (l + τ) j)) S.wt tok η V col μ
    simp only [AlgHom.fst_apply, AlgHom.snd_apply] at hsnd hfst
    rw [hfst, hsnd] at h₂
    exact h₂
  obtain ⟨hEr, hEfix⟩ := hproj
    (fun s => if hs : s ∈ singular (L.tensor (Z.tensorPower N)) (l + τ)
      then (val e₂ ⟨s, hs⟩ : (L.tensor (Z.tensorPower N)).space) else 0)
    (fun x hx s hs e => ⟨(congrArg (· ∈ _) (dif_pos hs)).mpr (val e₂ ⟨s, hs⟩).2,
      (congrArg (slice _ φ) (dif_pos hs)).trans (hpathE x hx ⟨s, hs⟩ e)⟩)
  have hfix : ∀ y, val e₂ (Ψ y) = Ψ y := fun y => Subtype.ext (by
    have := hEfix y
    rw [dif_pos (hmem y)] at this
    exact this)
  have hrange : ∀ s, val e₂ s ∈ LinearMap.range Ψ := fun s => by
    obtain ⟨y, hy⟩ := hEr s s.2
    rw [dif_pos s.2] at hy
    exact ⟨y, Subtype.ext hy⟩
  refine ⟨Ψ, fun a b hab => hinj (congrArg Subtype.val hab), ?_, le_antisymm ?_ ?_, fun f => ?_,
    fun i hi hi' y => ?_⟩
  · refine LinearMap.ext fun s => ?_
    obtain ⟨y, hy⟩ := hrange s
    rw [Module.End.mul_apply, ← hy]
    exact hfix y
  · rintro _ ⟨y, rfl⟩
    exact ⟨Ψ y, hfix y⟩
  · rintro _ ⟨s, rfl⟩
    exact hrange s
  · obtain ⟨A, hA, hAf⟩ := hfull f
    suffices hw : ∃ w, ∀ s : singular (L.tensor (Z.tensorPower N)) (l + τ),
        A s = (val w s : (L.tensor (Z.tensorPower N)).space) by
      obtain ⟨w, hw⟩ := hw
      exact ⟨w, fun y => Subtype.ext ((hw (Ψ y)).symm.trans (hAf y))⟩
    clear hAf
    induction hA using Algebra.adjoin_induction with
    | mem A hA =>
      rcases hA with ⟨i, hi, rfl⟩ | ⟨f', i, hi, rfl⟩ | ⟨j, ν, hj, rfl⟩
      · refine ⟨TwistLetter.freePair k N U i, fun s => ?_⟩
        simp only [val, TwistLetter.lift_freePair hpair, singularPair,
          dif_pos (show i + 1 < N from hi)]
        rfl
      · induction hg f' using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨u, rfl⟩ := hx
          refine ⟨TwistLetter.freePlace k N u i, fun s => ?_⟩
          simp only [val, TwistLetter.lift_freePlace hplace, singularPlace,
            dif_pos (show i < N from hi)]
          rfl
        | zero =>
          refine ⟨0, fun s => ?_⟩
          have h0 := powerSingle_linear (0 : Z ⟶ Z) 0 (1 : k) N i hi
          rw [one_smul, one_smul, add_zero, left_eq_add] at h0
          simp only [map_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero]
          change TensorProduct.map _ (powerSingle (0 : Z ⟶ Z) N i hi).toLinearMap _ = _
          rw [h0, TensorProduct.map_zero_right, LinearMap.zero_apply]
        | add a b _ _ ha hb =>
          obtain ⟨w₁, h₁⟩ := ha
          obtain ⟨w₂, h₂⟩ := hb
          refine ⟨w₁ + w₂, fun s => ?_⟩
          have := powerSingle_linear a b (1 : k) N i hi
          rw [one_smul, one_smul] at this
          rw [map_add, LinearMap.add_apply, Submodule.coe_add, ← h₁, ← h₂]
          change TensorProduct.map _ (powerSingle (a + b) N i hi).toLinearMap _ = _
          rw [this, TensorProduct.map_add_right]
          rfl
        | smul t a _ ha =>
          obtain ⟨w, hw⟩ := ha
          refine ⟨t • w, fun s => ?_⟩
          have h0 := powerSingle_linear (0 : Z ⟶ Z) 0 (1 : k) N i hi
          rw [one_smul, one_smul, add_zero, left_eq_add] at h0
          have := powerSingle_linear a 0 t N i hi
          rw [add_zero, h0, add_zero] at this
          rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul, ← hw]
          change TensorProduct.map _ (powerSingle (t • a) N i hi).toLinearMap _ = _
          rw [this, TensorProduct.map_smul_right]
          rfl
      · refine ⟨prefixWord sL θ (FreeAlgebra.ι k TwistLetter.loop) (TwistLetter.freePair k N U)
          (fun r j => TwistLetter.freePlace k N (d r) j) j ν, fun s => ?_⟩
        rw [show val _ = _ from (lift_prefixWord hpair hplace _ _ _ _ _).trans (hword j hj ν)]
        rfl
    | algebraMap t =>
      exact ⟨algebraMap k _ t, fun s => by simp [Module.algebraMap_end_apply]⟩
    | add a b _ _ ha hb =>
      obtain ⟨w₁, h₁⟩ := ha
      obtain ⟨w₂, h₂⟩ := hb
      exact ⟨w₁ + w₂, fun s => by simp [h₁, h₂]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨w₁, h₁⟩ := ha
      obtain ⟨w₂, h₂⟩ := hb
      exact ⟨w₁ * w₂, fun s => by rw [Module.End.mul_apply, h₂, h₁, map_mul]; rfl⟩
  · have hi'' : η.length + i + 1 < N := by omega
    simp only [val, FreeAlgebra.lift_ι_apply, TwistLetter.value, singularPair, dif_pos hi'']
    exact Subtype.ext (hbraid i hi hi'' y)

end Summands

end WeightRepresentation

end Canon
