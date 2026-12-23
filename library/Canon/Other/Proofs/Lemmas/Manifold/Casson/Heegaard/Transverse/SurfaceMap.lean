import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SmoothTuple.Differential
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Relator
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Maps of a handlebody's tuples to the representations of the surface

A smooth equivariant map which sends irreducible tuples to representations of the surface has
well-defined signs there. Two such maps which meet transversally modulo conjugation have a sign at
the meeting: the two images of the differentials then fill the kernel of that of the relator.

## Main definitions

* `Canon.CassonHeegaard.IsSurfaceMap`
* `Canon.CassonHeegaard.IsTransverseAt`

## Main results

* `Canon.CassonHeegaard.IsSurfaceMap.comp`
* `Canon.CassonHeegaard.IsTransverseAt.exists_hasLocalSign`
-/

noncomputable section

open Matrix Set Filter Topology Module Function
open scoped ContDiff

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords toCoords_ofCoords ofCoords_add ofCoords_smul)

variable {g : ℕ}

/-- A map of tuples that is smooth, commutes with conjugation and takes irreducible tuples to
representations of the surface. -/
structure IsSurfaceMap (f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)) : Prop where
  /-- The entries extend smoothly. -/
  smooth : IsSmoothFamily fun _ => f
  /-- It commutes with conjugation. -/
  map_conjugate : ∀ k u, f (conjugate k u) = conjugate k (f u)
  /-- Irreducible tuples give representations of the surface. -/
  mem : ∀ u, IsIrreducibleTuple u → f u ∈ surfaceRepresentations g

/-- Two maps meet transversally at a meeting when only the orbit is common to the images of their
differentials and is not killed. -/
def IsTransverseAt (f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2))
    (u v : SUTwoTuple (Fin g)) : Prop :=
  ∀ α β, differentialMatrix f u *ᵥ α + differentialMatrix h v *ᵥ β = 0 →
    ∃ m, α = orbitMatrix u *ᵥ m ∧ β = -(orbitMatrix v *ᵥ m)

/-- The restriction along generating words that satisfy the relation is a surface map. -/
theorem isSurfaceMap_restriction {w : Fin g × Fin 2 → FreeGroup (Fin g)}
    (hw : Subgroup.closure (Set.range w) = ⊤)
    (hrel : FreeGroup.lift w (SurfaceWord.orientableWord g) = 1) : IsSurfaceMap (restriction w) :=
  ⟨isSmoothFamily_wordMap w, fun k u => wordMap_conjugate w k u,
    fun u hu => handlebodyImage_subset_surfaceRepresentations hw hrel ⟨u, hu, rfl⟩⟩

/-- If the member `k` fixes a tuple and is not central, the members of the tuple commute. -/
theorem commute_of_conjugate_eq {ι : Type*} {x : SUTwoTuple ι} {k : SUTwoGroup}
    (hk : toCoords (k : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0) (hx : conjugate k x = x) (i j : ι) :
    Commute (x i) (x j) := by
  have hpar : ∀ i, crossProduct (toCoords (k : Matrix (Fin 2) (Fin 2) ℂ))
      (toCoords (x i : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := fun i =>
    (commute_iff_crossProduct_eq_zero k (x i)).1 (mul_inv_eq_iff_eq_mul.1 (congrFun hx i))
  rw [commute_iff_crossProduct_eq_zero]
  set c := toCoords (k : Matrix (Fin 2) (Fin 2) ℂ)
  set a := toCoords (x i : Matrix (Fin 2) (Fin 2) ℂ)
  set b := toCoords (x j : Matrix (Fin 2) (Fin 2) ℂ)
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hk
  have ha := hpar i
  have hb := hpar j
  have h : ∀ {a : Fin 3 → ℝ}, crossProduct c a = 0 → ∀ p q, a p * c q = a q * c p :=
    fun {a} ha p q => by
      simp only [cross_apply, funext_iff, Fin.forall_fin_succ] at ha
      simp at ha
      obtain ⟨h0, h1, h2⟩ := ha
      fin_cases p <;> fin_cases q <;> simp <;> linarith
  have key : ∀ p q, c m * (a p * b q - a q * b p) = 0 := fun p q => by
    linear_combination b q * h ha p m - b p * h ha q m + a m * h hb q p
  funext n
  refine (mul_eq_zero.1 (?_ : c m * crossProduct a b n = 0)).resolve_left hm
  fin_cases n <;> simp [cross_apply, key]

/-- A reducible tuple is fixed by conjugation by a member that is not central. -/
theorem exists_fixing_of_not_isIrreducibleTuple {ι : Type*} {u : SUTwoTuple ι}
    (hu : ¬IsIrreducibleTuple u) :
    ∃ k : SUTwoGroup, toCoords (k : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 ∧ conjugate k u = u := by
  rw [isIrreducibleTuple_iff] at hu
  simp only [not_exists, not_not] at hu
  by_cases h : ∃ i, toCoords (u i : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨u i, hi, funext fun j => mul_inv_eq_iff_eq_mul.2 (hu i j).eq⟩
  · simp only [not_exists, not_not] at h
    refine ⟨QuaternionExample.unit 0, fun e => ?_, funext fun j => mul_inv_eq_iff_eq_mul.2 ?_⟩
    · rw [QuaternionExample.coe_unit, suTwoUnit_eq_ofCoords, toCoords_ofCoords] at e
      simpa using congrFun e 0
    · exact ((commute_iff_crossProduct_eq_zero _ _).2 (by rw [h j]; exact map_zero _)).eq

namespace IsSurfaceMap

variable {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}

/-- It keeps irreducibility, both ways. -/
theorem isIrreducibleTuple_iff (hf : IsSurfaceMap f) (u : SUTwoTuple (Fin g)) :
    IsIrreducibleTuple (f u) ↔ IsIrreducibleTuple u := by
  refine ⟨fun hfu => by_contra fun hu => ?_, fun hu => (hf.mem u hu).2⟩
  obtain ⟨k, hk, hku⟩ := exists_fixing_of_not_isIrreducibleTuple hu
  obtain ⟨i, j, hij⟩ := (CassonHeegaard.isIrreducibleTuple_iff _).1 hfu
  exact hij (commute_of_conjugate_eq hk (by rw [← hf.map_conjugate, hku]) i j)

/-- An ambient isotopy after a surface map gives one. -/
theorem comp (hf : IsSurfaceMap f)
    {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hΦ : IsAmbientIsotopy Φ)
    (t : ℝ) : IsSurfaceMap (Φ t ∘ f) where
  smooth := by
    obtain ⟨F, G, hF, -, hFG⟩ := hΦ.smooth
    exact (IsSmoothFamily.comp (isSmoothFamily_iff.2
      ⟨fun _ => F t, (hF.comp ((contDiff_const (c := t)).prodMk contDiff_snd)),
        fun _ x => (hFG t x).1⟩) hf.smooth :)
  map_conjugate k u := by simp only [Function.comp_apply, hf.map_conjugate, hΦ.map_conjugate]
  mem u hu := (hΦ.isEquivariantIsotopy.bijOn t).mapsTo (hf.mem u hu)

/-- Signs at irreducible tuples are well defined. -/
theorem isSignDefinedAt (hf : IsSurfaceMap f) {u : SUTwoTuple (Fin g)}
    (hu : IsIrreducibleTuple u) : IsSignDefinedAt f u := by
  refine ⟨fun _ => hf.smooth.exists_differentiableAt 0 _, (hf.mem u hu).1, ?_, ?_,
    fun k => hf.map_conjugate k u, fun k => ?_⟩
  · ext l ⟨j, m⟩
    let c := fun t => Function.update u j (u j * oneParameter m t)
    have hc : HasTangents c := hasTangents_update u j m
    have hcu : c 0 = u := by simp [c, oneParameter_zero]
    have hT := hf.smooth.hasTangents_comp 0 hc
    have hv := hf.smooth.velocity_comp 0 hcu hc
    have e := velocity_wordMap (fun _ : Unit => SurfaceWord.orientableWord g) (u := f u)
      (c := fun t => f (c t)) (by rw [hcu]) hT
    rw [hv, velocity_update, Matrix.mulVec_single_one] at e
    have h0 : velocity (fun t => wordMap (fun _ : Unit => SurfaceWord.orientableWord g)
        (f (c t))) = 0 := by
      refine (velocity_congr (d := fun _ _ => 1) ((hc.eventually_isIrreducible (hcu ▸ hu)).mono
        fun t ht => funext fun _ => (hf.mem _ ht).1)).trans ?_
      funext p
      rw [velocity_eq (D := fun _ => 0) (fun _ => hasTangent_const 1) p.1 p.2]
      simp
    rw [h0] at e
    exact (congrFun e ((), l)).symm
  · ext r l
    have hv := hf.smooth.velocity_comp 0
      (u := u) (c := fun t => conjugate (oneParameter l t) u)
      (by funext i; simp [conjugate, oneParameter_zero]) (hasTangents_orbit u l)
    simp only [hf.map_conjugate] at hv
    exact (congrFun hv r).symm
  · ext r ⟨j, m⟩
    let c := fun t => Function.update u j (u j * oneParameter m t)
    have hc : HasTangents c := hasTangents_update u j m
    have hcu : c 0 = u := by simp [c, oneParameter_zero]
    have hT := hf.smooth.hasTangents_comp 0 hc
    have hv := hf.smooth.velocity_comp 0 hcu hc
    have hv' := hf.smooth.velocity_comp 0 (u := conjugate k u)
      (c := fun t => conjugate k (c t)) (by rw [hcu]) fun i => by
        obtain ⟨D, hD⟩ := hc i
        obtain ⟨E, hE, -⟩ := hD.conj k
        exact ⟨E, hE⟩
    simp only [hf.map_conjugate] at hv'
    rw [velocity_conjugate k hT, hv, velocity_conjugate k hc, velocity_update,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at hv'
    exact (congrFun hv' r).symm

end IsSurfaceMap

/-- The orbit of an irreducible tuple has three independent directions. -/
theorem orbitMatrix_mulVec_injective {ι : Type*} {u : SUTwoTuple ι} (hu : IsIrreducibleTuple u) :
    Function.Injective (orbitMatrix u).mulVec := by
  intro a b hab
  refine sub_eq_zero.1 (eq_zero_of_forall_fixed hu fun i => ?_)
  have e : adMatrix (u i)⁻¹ *ᵥ (a - b) = a - b := by
    rw [← sub_eq_zero]
    funext m
    have := congrFun hab (i, m)
    simp only [Matrix.mulVec, dotProduct, orbitMatrix_eq] at this
    change ((adMatrix (u i)⁻¹ *ᵥ (a - b)) - (a - b)) m = 0
    rw [← Matrix.one_mulVec (a - b), Matrix.mulVec_mulVec, Matrix.mul_one, ← Matrix.sub_mulVec,
      Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero]
    exact this
  conv_lhs => rw [← e]
  rw [Matrix.mulVec_mulVec, ← adMatrix_mul, mul_inv_cancel, adMatrix_one, Matrix.one_mulVec]

/-- Independent columns in given places complete to a matrix of positive determinant. -/
theorem exists_det_pos_extending {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (O : Matrix n k ℝ) (hO : Function.Injective O.mulVec) (e : k ↪ n)
    (hex : ∃ c, c ∉ Set.range e) :
    ∃ A : Matrix n n ℝ, 0 < A.det ∧ ∀ r l, A r (e l) = O r l := by
  classical
  obtain ⟨c, hc⟩ := hex
  have hli : LinearIndependent ℝ O.col := Matrix.mulVec_injective_iff.1 hO
  let b := Basis.sumExtend hli
  let J := Module.Basis.sumExtendIndex hli
  have : Fintype (k ⊕ J) := FiniteDimensional.fintypeBasisIndex b
  have : Fintype J := Fintype.ofInjective (Sum.inr : J → k ⊕ J) Sum.inr_injective
  have hcard : Fintype.card J = Fintype.card {x // x ∉ Set.range e} := by
    have h1 := Module.finrank_eq_nat_card_basis b
    rw [Module.finrank_fintype_fun_eq_card, Nat.card_sum, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card] at h1
    have h2 : Fintype.card {x // x ∈ Set.range e} = Fintype.card k :=
      Set.card_range_of_injective e.injective
    have h3 := Fintype.card_subtype_compl fun x => x ∈ Set.range e
    have h4 : Fintype.card n = Fintype.card k + Fintype.card J := h1
    rw [h3, h2]
    omega
  let σ : n ≃ k ⊕ J := (Equiv.sumCompl fun x => x ∈ Set.range e).symm.trans
    (Equiv.sumCongr (Equiv.ofInjective e e.injective).symm (Fintype.equivOfCardEq hcard).symm)
  have hσ : ∀ l, σ (e l) = Sum.inl l := fun l => by
    simp [σ, Equiv.sumCompl_symm_apply_of_pos]
  let A : Matrix n n ℝ := Matrix.of fun r x => b (σ x) r
  have hA : ∀ r l, A r (e l) = O r l := fun r l => by
    simp only [A, Matrix.of_apply, hσ]
    simp only [b, Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
    rfl
  have hd : A.det ≠ 0 := by
    have : LinearIndependent ℝ A.col :=
      b.linearIndependent.comp σ σ.injective
    exact (Matrix.linearIndependent_cols_iff_isUnit.1 this).map Matrix.detMonoidHom |>.ne_zero
  rcases hd.lt_or_gt with h | h
  · refine ⟨A.updateCol c ((-1 : ℝ) • fun r => A r c), ?_, fun r l => ?_⟩
    · rw [Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
      linarith
    · rw [Matrix.updateCol_ne fun e' => hc ⟨l, e'⟩, hA]
  · exact ⟨A, h, hA⟩

/-- A transverse meeting of surface maps has a sign. -/
theorem IsTransverseAt.exists_hasLocalSign
    {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} {u v : SUTwoTuple (Fin g)}
    (H : IsTransverseAt f h u v) (hf : IsSurfaceMap f) (hh : IsSurfaceMap h)
    (hu : IsIrreducibleTuple u) (hv : IsIrreducibleTuple v) (he : f u = h v) :
    ∃ s, HasLocalSign f h u v s := by
  have hDu := hf.isSignDefinedAt hu
  have hEv := hh.isSignDefinedAt hv
  set D := differentialMatrix f u with hD
  set E := differentialMatrix h v with hE
  set J := orbitMatrix (h v) with hJ
  set R := relatorDifferential (h v) with hR
  have hJD : D * orbitMatrix u = J := by rw [hD, hDu.mul_orbit, he]
  obtain ⟨i, j, hij⟩ := (isIrreducibleTuple_iff u).1 hu
  have hg : 2 ≤ g := by
    by_contra! hg
    exact hij (by rw [show i = j from Fin.ext (by omega)])
  let last : Fin 3 ↪ Fin g × Fin 3 :=
    ⟨fun l => (⟨g - 1, by omega⟩, l), fun a b e => congrArg Prod.snd e⟩
  have hlast : ∃ c, c ∉ Set.range last := ⟨(⟨0, by omega⟩, 0), by
    rintro ⟨l, hl⟩
    have : g - 1 = 0 := congrArg (fun x : Fin g × Fin 3 => (x.1 : ℕ)) hl
    omega⟩
  obtain ⟨A, dA, hA⟩ := exists_det_pos_extending _ (orbitMatrix_mulVec_injective hu) last hlast
  obtain ⟨B, dB, hB⟩ := exists_det_pos_extending _ (orbitMatrix_mulVec_injective hv) last hlast
  have hA' : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → A r (i, l) = orbitMatrix u r l :=
    fun r l i hi => by
      rw [← hA r l]
      exact congrArg (A r) (Prod.ext (Fin.ext (show (i : ℕ) = g - 1 by omega)) rfl)
  have hB' : ∀ r l, ∀ i : Fin g, (i : ℕ) + 1 = g → B r (i, l) = orbitMatrix v r l :=
    fun r l i hi => by
      rw [← hB r l]
      exact congrArg (B r) (Prod.ext (Fin.ext (show (i : ℕ) = g - 1 by omega)) rfl)
  have hirr : IsIrreducibleTuple (h v) := (hh.mem v hv).2
  let G := R * Rᵀ
  have hG : IsUnit G.det := isUnit_det_relatorDifferential_gram hirr
  let N := Rᵀ * G⁻¹
  have hRN : R * N = 1 := by rw [← Matrix.mul_assoc]; exact Matrix.mul_nonsing_inv G hG
  set F := intersectionFrame D E A B J N with hFdef
  have hd : F.det ≠ 0 := by
    let W := LinearMap.range F.mulVecLin
    have hcolF : ∀ c, F.col c ∈ W := fun c => ⟨Pi.single c 1, by simp⟩
    have hDW : ∀ α, D *ᵥ α ∈ W := fun α => by
      obtain ⟨a, rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 dA.ne'))) α
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_eq_sum]
      refine Submodule.sum_mem _ fun p _ => ?_
      rw [op_smul_eq_smul]
      refine Submodule.smul_mem _ _ ?_
      convert hcolF (slotLeft p) using 1
      funext r
      exact (intersectionFrame_slotLeft (fun r l i hi =>
        (mul_last_eq hA' r l i hi).trans (by rw [hJD])) r p).symm
    have hEW : ∀ β, E *ᵥ β ∈ W := fun β => by
      obtain ⟨b, rfl⟩ := (Matrix.mulVec_surjective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 dB.ne'))) β
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_eq_sum]
      refine Submodule.sum_mem _ fun p _ => ?_
      rw [op_smul_eq_smul]
      refine Submodule.smul_mem _ _ ?_
      convert hcolF (slotRight p) using 1
      funext r
      exact (intersectionFrame_slotRight (fun r l i hi =>
        (mul_last_eq hB' r l i hi).trans (congrFun (congrFun hEv.mul_orbit r) l)) r p).symm
    have hNW : ∀ ν, N *ᵥ ν ∈ W := fun ν => by
      rw [Matrix.mulVec_eq_sum]
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [op_smul_eq_smul]
      refine Submodule.smul_mem _ _ ?_
      have hpos := position_slot (g := g) (2 * g - 1) (by omega) l
      convert hcolF (slot (2 * g - 1) (by omega), l) using 1
      funext r
      rw [Matrix.col_apply, hFdef, intersectionFrame_apply, dif_neg (by omega), dif_neg (by omega),
        if_neg (by omega)]
      rfl
    let L : ((Fin g × Fin 3 → ℝ) × (Fin g × Fin 3 → ℝ)) →ₗ[ℝ] ((Fin g × Fin 2) × Fin 3 → ℝ) :=
      D.mulVecLin.coprod E.mulVecLin
    let O : (Fin 3 → ℝ) →ₗ[ℝ] (Fin g × Fin 3 → ℝ) × (Fin g × Fin 3 → ℝ) :=
      (orbitMatrix u).mulVecLin.prod (-(orbitMatrix v).mulVecLin)
    have hker : L.ker = O.range := by
      ext ⟨α, β⟩
      constructor
      · intro hz
        obtain ⟨m, rfl, rfl⟩ := H α β hz
        exact ⟨m, rfl⟩
      · rintro ⟨m, hm⟩
        rw [← hm]
        show D *ᵥ (orbitMatrix u *ᵥ m) + E *ᵥ -(orbitMatrix v *ᵥ m) = 0
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hJD, hE, hEv.mul_orbit,
          add_neg_cancel]
    have hOinj : Function.Injective O := fun a b hab =>
      orbitMatrix_mulVec_injective hu (congrArg Prod.fst hab)
    have hRD : R * D = 0 := by rw [hR, ← he]; exact hDu.relator_mul
    have hRE : R * E = 0 := hEv.relator_mul
    have hle : L.range ≤ R.mulVecLin.ker := by
      rintro _ ⟨⟨α, β⟩, rfl⟩
      show R *ᵥ (D *ᵥ α + E *ᵥ β) = 0
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hRD, hRE]
      simp
    have hsurjR : Function.Surjective R.mulVecLin := fun y => ⟨N *ᵥ y, by
      show R *ᵥ (N *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, hRN, Matrix.one_mulVec]⟩
    have heq : L.range = R.mulVecLin.ker := by
      refine Submodule.eq_of_le_of_finrank_eq hle ?_
      have h1 := L.finrank_range_add_finrank_ker
      have h2 := R.mulVecLin.finrank_range_add_finrank_ker
      rw [hker, LinearMap.finrank_range_of_inj hOinj] at h1
      rw [LinearMap.range_eq_top.2 hsurjR, finrank_top] at h2
      simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
        Fintype.card_fin] at h1 h2
      omega
    refine ((Matrix.isUnit_iff_isUnit_det F).1
      (Matrix.mulVec_surjective_iff_isUnit.1 fun w => ?_)).ne_zero
    have hwW : w ∈ W := by
      have hk : w - N *ᵥ (R *ᵥ w) ∈ L.range := by
        rw [heq]
        show R *ᵥ (w - N *ᵥ (R *ᵥ w)) = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec (M := R) (N := N), hRN, Matrix.one_mulVec,
          sub_self]
      obtain ⟨⟨α, β⟩, hαβ⟩ := hk
      rw [← sub_add_cancel w (N *ᵥ (R *ᵥ w)), ← hαβ]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hDW α) (hEW β)) (hNW _)
    exact hwW
  refine ⟨if 0 < F.det then 1 else -1, he, ⟨hDu.isTangentAt, hEv.isTangentAt⟩, A, B, N, dA, dB,
    by rw [← hR, hRN]; simp, hA', hB', ?_⟩
  intro d
  rcases hd.lt_or_gt with hlt | hgt
  · exact Or.inr ⟨hlt, if_neg (not_lt.2 hlt.le)⟩
  · exact Or.inl ⟨hgt, if_pos hgt⟩

end Canon.CassonHeegaard

end
