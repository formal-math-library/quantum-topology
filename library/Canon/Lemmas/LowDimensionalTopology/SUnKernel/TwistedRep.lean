/-
Twisted representations of a surface group in SU(n) and automorphisms that fix their traces.
-/
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.BendDegree
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.GenericRep

/-!
# Twisted representations and bending

A twisted representation sends the relator of a surface group to a given central element.  Two
twisted sides glue to one, and can be bent along a torus that commutes with the value at the
separating curve.  An endomorphism is trace fixing when it changes the trace of every twisted
representation at each element by a factor that depends only on the element.

## Main results

* `LowDimensionalTopology.SUnKernel.length_le_of_trace_eq`: a word that alternates `L` times between the
  sides has bending degree `L`.
* `LowDimensionalTopology.SUnKernel.exists_pair_ratio`: the comparison of the top coefficients for products
  of one element from each side.
-/

open Matrix Port.SurfaceWord

noncomputable section

namespace LowDimensionalTopology.SUnKernel

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : Type*} {m q : ℕ} {ζ : ℂ}

/-- A representation of the free group sending the relator `r` to the scalar `ζ`. -/
def IsTwistedRep (ζ : ℂ) (r : FreeGroup ι) (σ : FreeGroup ι →* specialUnitaryGroup κ ℂ) : Prop :=
  (σ r : Matrix κ κ ℂ) = ζ • 1

variable (κ) in
/-- An endomorphism of the group with relator `r` under which the trace of every twisted
representation at an element changes by a factor depending on the element alone. -/
def TraceFixing (ζ : ℂ) (r : FreeGroup ι) (φ : PresentedGroup {r} →* PresentedGroup {r}) : Prop :=
  ∀ w w' : FreeGroup ι, PresentedGroup.mk {r} w' = φ (PresentedGroup.mk {r} w) →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ σ : FreeGroup ι →* specialUnitaryGroup κ ℂ, IsTwistedRep ζ r σ →
      Matrix.trace (σ w' : Matrix κ κ ℂ) = c * Matrix.trace (σ w : Matrix κ κ ℂ)

/-- Twisted representations take scalar values, that do not depend on them, at the consequences of
the relator. -/
theorem exists_zpow_of_mem_normalClosure (hζ : ζ ≠ 0) {r v : FreeGroup ι}
    (hv : v ∈ Subgroup.normalClosure ({r} : Set (FreeGroup ι))) :
    ∃ j : ℤ, ∀ σ : FreeGroup ι →* specialUnitaryGroup κ ℂ, IsTwistedRep ζ r σ →
      (σ v : Matrix κ κ ℂ) = ζ ^ j • 1 := by
  induction hv using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨k, rfl⟩ := isConj_iff.1 hax
    rw [Set.mem_singleton_iff.1 ha]
    refine ⟨1, fun σ hσ => ?_⟩
    have hu := mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (σ k).2).1
    rw [map_mul, map_mul, map_inv, zpow_one]
    show (σ k : Matrix κ κ ℂ) * (σ r : Matrix κ κ ℂ) * star (σ k : Matrix κ κ ℂ) = _
    rw [show (σ r : Matrix κ κ ℂ) = ζ • 1 from hσ, Matrix.mul_smul, Matrix.smul_mul, mul_one, hu]
  | one => exact ⟨0, fun σ _ => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨i + j, fun σ hσ => by
      rw [map_mul]
      show (σ x : Matrix κ κ ℂ) * (σ y : Matrix κ κ ℂ) = _
      rw [hi σ hσ, hj σ hσ, smul_mul_smul_comm, mul_one, zpow_add₀ hζ]⟩
  | inv x _ hx =>
    obtain ⟨i, hi⟩ := hx
    refine ⟨-i, fun σ hσ => ?_⟩
    have h := mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (σ x).2).1
    rw [hi σ hσ, Matrix.smul_mul, one_mul] at h
    rw [map_inv]
    show star (σ x : Matrix κ κ ℂ) = _
    rw [hi σ hσ, ← one_smul ℂ (star (ζ ^ i • (1 : Matrix κ κ ℂ))),
      ← inv_mul_cancel₀ (zpow_ne_zero i hζ), ← smul_smul, h, _root_.zpow_neg]

/-- Conjugation keeps an endomorphism trace fixing. -/
theorem TraceFixing.conj {r : FreeGroup ι} {φ : PresentedGroup {r} →* PresentedGroup {r}}
    (h : TraceFixing κ ζ r φ) (v : PresentedGroup {r}) :
    TraceFixing κ ζ r ((MulAut.conj v).toMonoidHom.comp φ) := by
  intro w w' hw
  obtain ⟨v', rfl⟩ := PresentedGroup.mk_surjective {r} v
  obtain ⟨c, hc, hσ⟩ := h w (v'⁻¹ * w' * v') (by
    rw [map_mul, map_mul, map_inv, hw]
    simp [mul_assoc])
  refine ⟨c, hc, fun σ hs => ?_⟩
  rw [← hσ σ hs, map_mul, map_mul, map_inv]
  show Matrix.trace (σ w' : Matrix κ κ ℂ) =
    Matrix.trace (star (σ v' : Matrix κ κ ℂ) * (σ w' : Matrix κ κ ℂ) * (σ v' : Matrix κ κ ℂ))
  rw [trace_mul_comm, ← mul_assoc, mem_unitaryGroup_iff.1
    (mem_specialUnitaryGroup_iff.1 (σ v').2).1, one_mul]

section Sides

/-- The free group of the first handle, in that of all the handles. -/
def sideA (m : ℕ) : FreeGroup (Fin 1 × Fin 2) →* FreeGroup (Fin (m + 1) × Fin 2) :=
  FreeGroup.map fun r => (0, r.2)

/-- The free group of the other handles, in that of all the handles. -/
def sideB (m : ℕ) : FreeGroup (Fin m × Fin 2) →* FreeGroup (Fin (m + 1) × Fin 2) :=
  FreeGroup.map (Prod.map Fin.succ id)

/-- The relator is the product of the curves of the two sides. -/
theorem orientableWord_eq_sides (m : ℕ) :
    orientableWord (m + 1) = sideA m (orientableWord 1) * sideB m (orientableWord m) := by
  rw [Port.CharacterVariety.CharacterRigidity.orientableWord_succ m,
    Port.CharacterVariety.CharacterRigidity.orientableWord_succ 0]
  simp [sideA, sideB, orientableWord, FreeGroup.map.comp, Function.comp_def]

/-- The representation with given restrictions to the sides. -/
def glueRep {H : Type*} [Group H] (σA : FreeGroup (Fin 1 × Fin 2) →* H)
    (σB : FreeGroup (Fin m × Fin 2) →* H) : FreeGroup (Fin (m + 1) × Fin 2) →* H :=
  FreeGroup.lift fun r => Fin.cases (σA (.of (0, r.2))) (fun i => σB (.of (i, r.2))) r.1

@[simp] theorem glueRep_sideA {H : Type*} [Group H] (σA : FreeGroup (Fin 1 × Fin 2) →* H)
    (σB : FreeGroup (Fin m × Fin 2) →* H) (a : FreeGroup (Fin 1 × Fin 2)) :
    glueRep σA σB (sideA m a) = σA a :=
  DFunLike.congr_fun (f := (glueRep σA σB).comp (sideA m)) (g := σA)
    (FreeGroup.ext_hom _ _ fun r => by
      obtain ⟨i, j⟩ := r
      simp [glueRep, sideA, Subsingleton.elim i 0]) a

@[simp] theorem glueRep_sideB {H : Type*} [Group H] (σA : FreeGroup (Fin 1 × Fin 2) →* H)
    (σB : FreeGroup (Fin m × Fin 2) →* H) (b : FreeGroup (Fin m × Fin 2)) :
    glueRep σA σB (sideB m b) = σB b :=
  DFunLike.congr_fun (f := (glueRep σA σB).comp (sideB m)) (g := σB)
    (FreeGroup.ext_hom _ _ fun r => by simp [glueRep, sideB]) b

/-- A twisted pair glues to a twisted representation. -/
theorem isTwistedRep_glueRep {σA : FreeGroup (Fin 1 × Fin 2) →* specialUnitaryGroup κ ℂ}
    {σB : FreeGroup (Fin m × Fin 2) →* specialUnitaryGroup κ ℂ} (h : IsTwistedPair ζ σA σB) :
    IsTwistedRep ζ (orientableWord (m + 1)) (glueRep σA σB) := by
  rw [IsTwistedRep, orientableWord_eq_sides, map_mul, glueRep_sideA, glueRep_sideB]
  exact h

/-- The sides of a twisted pair may be exchanged. -/
theorem IsTwistedPair.symm {pA pB : ℕ}
    {σA : FreeGroup (Fin pA × Fin 2) →* specialUnitaryGroup κ ℂ}
    {σB : FreeGroup (Fin pB × Fin 2) →* specialUnitaryGroup κ ℂ} (h : IsTwistedPair ζ σA σB) :
    IsTwistedPair ζ σB σA := by
  set A : Matrix κ κ ℂ := (σA (orientableWord pA)).1
  have h1 : star A * A = 1 :=
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (σA (orientableWord pA)).2).1
  show (σB (orientableWord pB)).1 * A = ζ • 1
  calc (σB (orientableWord pB)).1 * A
      = star A * (A * (σB (orientableWord pB)).1) * A := by rw [← mul_assoc (star A), h1, one_mul]
    _ = ζ • 1 := by rw [show A * (σB (orientableWord pB)).1 = ζ • 1 from h, Matrix.mul_smul,
          Matrix.smul_mul, mul_one, h1]

/-- An element of a generator is not a power of the relator. -/
theorem of_notMem_zpowers {p : ℕ} (r : Fin p × Fin 2) :
    FreeGroup.of r ∉ Subgroup.zpowers (orientableWord p) := by
  rintro ⟨k, hk⟩
  let f : FreeGroup (Fin p × Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun s => Multiplicative.ofAdd (if s = r then 1 else 0)
  have h0 : f (orientableWord p) = 1 := by
    rw [orientableWord, map_list_prod]
    refine List.prod_eq_one fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _
  have := congrArg f hk
  simp only [map_zpow, h0, _root_.one_zpow] at this
  simp [f] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by simp)

end Sides

section Bend

/-- The element of the torus, normalised. -/
theorem bendDiag_mem {i j : κ} (hij : i ≠ j) {t : ℂ} (ht : ‖t‖ = 1) :
    diagonal (bendDiag i j t) ∈ specialUnitaryGroup κ ℂ := by
  have h1 : t * star t = 1 := by simp [← starRingEnd_apply, Complex.mul_conj', ht]
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp only [Pi.star_apply, bendDiag]
    split_ifs <;> first | exact h1 | (rw [star_star, mul_comm]; exact h1) | simp
  · rw [det_diagonal, Finset.prod_eq_mul i j hij (fun a _ ha => by simp [bendDiag, ha.1, ha.2])
      (by simp) (by simp)]
    simpa [bendDiag, hij.symm] using h1

/-- Bending keeps a pair with diagonal curve twisted. -/
theorem IsTwistedPair.bend {pA pB : ℕ} {μ : κ → ℂ}
    {σA : FreeGroup (Fin pA × Fin 2) →* specialUnitaryGroup κ ℂ}
    {σB : FreeGroup (Fin pB × Fin 2) →* specialUnitaryGroup κ ℂ} (h : IsTwistedPair ζ σA σB)
    (hμ : (σA (orientableWord pA) : Matrix κ κ ℂ) = diagonal μ) {T : specialUnitaryGroup κ ℂ}
    {d : κ → ℂ} (hT : (T : Matrix κ κ ℂ) = diagonal d) :
    IsTwistedPair ζ σA ((MulAut.conj T).toMonoidHom.comp σB) := by
  have hTT : (T : Matrix κ κ ℂ) * star (T : Matrix κ κ ℂ) = 1 :=
    mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 T.2).1
  show (σA (orientableWord pA) : Matrix κ κ ℂ) * ((T : Matrix κ κ ℂ) *
    (σB (orientableWord pB) : Matrix κ κ ℂ) * star (T : Matrix κ κ ℂ)) = ζ • 1
  rw [← mul_assoc, ← mul_assoc,
    show (σA (orientableWord pA) : Matrix κ κ ℂ) * (T : Matrix κ κ ℂ) =
      (T : Matrix κ κ ℂ) * (σA (orientableWord pA) : Matrix κ κ ℂ) by
      rw [hμ, hT, diagonal_mul_diagonal, diagonal_mul_diagonal]; simp [mul_comm],
    mul_assoc (T : Matrix κ κ ℂ), h, Matrix.mul_smul, Matrix.smul_mul, mul_one, hTT]

variable (κ) in
/-- The trace at `w` of the bent twisted pairs with diagonal curve has degree at most `d`. -/
def BendDegreeLE (ζ : ℂ) (w : FreeGroup (Fin (m + 1) × Fin 2)) (d : ℕ) : Prop :=
  ∀ (i j : κ), i ≠ j → ∀ (σA : FreeGroup (Fin 1 × Fin 2) →* specialUnitaryGroup κ ℂ)
    (σB : FreeGroup (Fin m × Fin 2) →* specialUnitaryGroup κ ℂ) (μ : κ → ℂ),
    IsTwistedPair ζ σA σB → (σA (orientableWord 1) : Matrix κ κ ℂ) = diagonal μ →
    ∃ P : Polynomial ℂ, P.natDegree ≤ 4 * d ∧ ∀ (t : ℂ), ‖t‖ = 1 →
      ∀ T : specialUnitaryGroup κ ℂ, (T : Matrix κ κ ℂ) = diagonal (bendDiag i j t) →
        P.eval t = t ^ (2 * d) *
          Matrix.trace (glueRep σA ((MulAut.conj T).toMonoidHom.comp σB) w : Matrix κ κ ℂ)

/-- The elements of the first side have degree zero. -/
theorem bendDegreeLE_sideA (a : FreeGroup (Fin 1 × Fin 2)) :
    BendDegreeLE κ ζ (sideA m a) 0 := fun i j _ σA σB μ _ _ =>
  ⟨Polynomial.C (Matrix.trace (σA a : Matrix κ κ ℂ)), by simp, fun t _ T _ => by simp⟩

/-- The elements of the other side have degree zero. -/
theorem bendDegreeLE_sideB (b : FreeGroup (Fin m × Fin 2)) :
    BendDegreeLE κ ζ (sideB m b) 0 := fun i j _ σA σB μ _ _ =>
  ⟨Polynomial.C (Matrix.trace (σB b : Matrix κ κ ℂ)), by simp, fun t _ T _ => by
    rw [glueRep_sideB]
    show _ = _ * Matrix.trace ((T : Matrix κ κ ℂ) * (σB b : Matrix κ κ ℂ) * star (T : Matrix κ κ ℂ))
    rw [trace_mul_comm, ← mul_assoc, mem_unitaryGroup_iff'.1
      (mem_specialUnitaryGroup_iff.1 T.2).1, one_mul]
    simp⟩

/-- A product of pairs of elements of the two sides. -/
def pairsWord (l : List (FreeGroup (Fin 1 × Fin 2) × FreeGroup (Fin m × Fin 2))) :
    FreeGroup (Fin (m + 1) × Fin 2) :=
  (l.map fun p => sideA m p.1 * sideB m p.2).prod

/-- The value of a bent representation at a product of pairs. -/
theorem coe_glueRep_pairsWord (i j : κ) {t : ℂ}
    (σA : FreeGroup (Fin 1 × Fin 2) →* specialUnitaryGroup κ ℂ)
    (σB : FreeGroup (Fin m × Fin 2) →* specialUnitaryGroup κ ℂ) {T : specialUnitaryGroup κ ℂ}
    (hT : (T : Matrix κ κ ℂ) = diagonal (bendDiag i j t))
    (l : List (FreeGroup (Fin 1 × Fin 2) × FreeGroup (Fin m × Fin 2))) :
    (glueRep σA ((MulAut.conj T).toMonoidHom.comp σB) (pairsWord l) : Matrix κ κ ℂ) =
      bentProd i j t
        (l.map fun p => ((σA p.1 : Matrix κ κ ℂ), (σB p.2 : Matrix κ κ ℂ))) := by
  rw [pairsWord, map_list_prod, List.map_map, SubmonoidClass.coe_list_prod, List.map_map, bentProd,
    List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  simp only [Function.comp_apply, map_mul, glueRep_sideA, glueRep_sideB]
  show (σA p.1 : Matrix κ κ ℂ) * ((T : Matrix κ κ ℂ) * (σB p.2 : Matrix κ κ ℂ) *
    star (T : Matrix κ κ ℂ)) = _
  rw [hT]

/-- A product of at most `d` pairs has degree at most `d`. -/
theorem bendDegreeLE_pairsWord {d : ℕ}
    {l : List (FreeGroup (Fin 1 × Fin 2) × FreeGroup (Fin m × Fin 2))} (hl : l.length ≤ d) :
    BendDegreeLE κ ζ (pairsWord l) d := by
  intro i j hij σA σB μ _ _
  obtain ⟨P, hP, hP'⟩ := exists_bendTrace i j hij (d := d)
    (l := l.map fun p => ((σA p.1 : Matrix κ κ ℂ), (σB p.2 : Matrix κ κ ℂ))) (by simpa using hl)
  exact ⟨P, hP, fun t ht T hT => by rw [hP' t ht, coe_glueRep_pairsWord i j σA σB hT]⟩

/-- **Bending bounds the length.**  If the traces at a product of pairs of elements outside the
powers of the curve are proportional to those at an element of degree at most `d`, there are at
most `d` pairs. -/
theorem length_le_of_trace_eq (hζ : ζ ^ (q + 1 + 1) = 1) {p d : ℕ}
    {l : List (FreeGroup (Fin 1 × Fin 2) × FreeGroup (Fin (p + 1) × Fin 2))}
    (hl : ∀ x ∈ l, x.1 ∉ Subgroup.zpowers (orientableWord 1) ∧
      x.2 ∉ Subgroup.zpowers (orientableWord (p + 1)))
    {w : FreeGroup (Fin (p + 1 + 1) × Fin 2)} (hw : BendDegreeLE (Fin (q + 1 + 1)) ζ w d) (c : ℂ)
    (htr : ∀ σ : FreeGroup (Fin (p + 1 + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ,
      IsTwistedRep ζ (orientableWord (p + 1 + 1)) σ →
        Matrix.trace (σ (pairsWord l) : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) =
          c * Matrix.trace (σ w : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ)) :
    l.length ≤ d := by
  classical
  obtain ⟨σA, σB, μ, hpair, hμ, -, ha, hb⟩ := exists_generic_pair q 0 p hζ
    (l.map Prod.fst).toFinset (l.map Prod.snd).toFinset
    (by simp only [List.mem_toFinset, List.mem_map]; rintro a ⟨x, hx, rfl⟩; exact (hl x hx).1)
    (by simp only [List.mem_toFinset, List.mem_map]; rintro b ⟨x, hx, rfl⟩; exact (hl x hx).2)
    {1} (by simp)
  have h01 : (0 : Fin (q + 1 + 1)) ≠ 1 := by simp
  obtain ⟨P, hP, hPev⟩ := hw 0 1 h01 σA σB μ hpair hμ
  have := le_of_bendTrace_eq (0 : Fin (q + 1 + 1)) 1 h01 (d := d)
    (l := l.map fun x => ((σA x.1 : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ),
      (σB x.2 : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ))) ?_ hP c fun t ht => ?_
  · simpa using this
  · simp only [List.mem_map]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ha ⟨1, by simp⟩ x.1 (List.mem_toFinset.2 (List.mem_map_of_mem hx)) 1 0 h01.symm,
      hb ⟨1, by simp⟩ x.2 (List.mem_toFinset.2 (List.mem_map_of_mem hx)) 0 1 h01⟩
  · let T : specialUnitaryGroup (Fin (q + 1 + 1)) ℂ := ⟨_, bendDiag_mem h01 ht⟩
    rw [hPev t ht T rfl, ← coe_glueRep_pairsWord 0 1 σA σB (T := T) rfl,
      htr _ (isTwistedRep_glueRep (hpair.bend hμ (T := T) rfl))]
    ring

/-- **The top coefficients at one element from each side.**  If the traces at the products of
`a'` and `b'` and of `a` and `b` are proportional, at a pair in general position the products of
opposite entries are, by the same factor. -/
theorem exists_pair_ratio (hζ : ζ ^ (q + 1 + 1) = 1) {p : ℕ} {a a' : FreeGroup (Fin 1 × Fin 2)}
    {b b' : FreeGroup (Fin (p + 1) × Fin 2)} (ha : a ∉ Subgroup.zpowers (orientableWord 1))
    (hb : b ∉ Subgroup.zpowers (orientableWord (p + 1))) {c : ℂ}
    (htr : ∀ σ : FreeGroup (Fin (p + 1 + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ,
      IsTwistedRep ζ (orientableWord (p + 1 + 1)) σ →
        Matrix.trace (σ (sideA (p + 1) a' * sideB (p + 1) b') :
            Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) =
          c * Matrix.trace (σ (sideA (p + 1) a * sideB (p + 1) b) :
            Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ))
    (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k) :
    ∃ (σA : FreeGroup (Fin 1 × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ)
      (σB : FreeGroup (Fin (p + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ)
      (μ : Fin (q + 1 + 1) → ℂ), IsTwistedPair ζ σA σB ∧
      (σA (orientableWord 1) : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) = diagonal μ ∧
      (∀ k ∈ K, ∀ i j, i ≠ j → μ i ^ k ≠ μ j ^ k) ∧
      ∀ i j, i ≠ j →
        (σA a).1 j i * (σB b).1 i j ≠ 0 ∧
        (σA a').1 j i * (σB b').1 i j = c * ((σA a).1 j i * (σB b).1 i j) := by
  classical
  obtain ⟨σA, σB, μ, hpair, hμ, hk, hA, hB⟩ := exists_generic_pair q 0 p hζ {a} {b}
    (by simpa using ha) (by simpa using hb) (insert 1 K) (by simpa using hK)
  refine ⟨σA, σB, μ, hpair, hμ,
    fun k hkK => hk (Finset.singleton_nonempty a) k (Finset.mem_insert_of_mem hkK), fun i j hij =>
      ⟨mul_ne_zero (hA ⟨1, by simp⟩ a (by simp) j i hij.symm)
        (hB ⟨1, by simp⟩ b (by simp) i j hij), ?_⟩⟩
  set M := Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ
  set l : List (M × M) := [((σA a).1, (σB b).1)]
  set l' : List (M × M) := [((σA a').1, (σB b').1)]
  have hev : ∀ t : ℂ, ‖t‖ = 1 → (Matrix.trace (bendWord i j l')).eval t =
      (Polynomial.C c * Matrix.trace (bendWord i j l)).eval t := fun t ht => by
    have hh : ∀ l : List (M × M), (Matrix.trace (bendWord i j l)).eval t =
        t ^ (2 * l.length) * Matrix.trace (bentProd i j t l) := fun l => by
      rw [show (Matrix.trace (bendWord i j l)).eval t =
          Matrix.trace ((bendWord i j l).map (Polynomial.eval t)) from
        AddMonoidHom.map_trace (Polynomial.evalRingHom t) _, eval_bendWord i j ht, trace_smul,
        smul_eq_mul]
    let T : specialUnitaryGroup (Fin (q + 1 + 1)) ℂ := ⟨_, bendDiag_mem hij ht⟩
    have h := htr _ (isTwistedRep_glueRep (hpair.bend hμ (T := T) rfl))
    have e : ∀ x y, pairsWord [(x, y)] = sideA (p + 1) x * sideB (p + 1) y := fun x y => by
      simp [pairsWord]
    rw [← e, ← e, coe_glueRep_pairsWord i j σA σB (T := T) rfl,
      coe_glueRep_pairsWord i j σA σB (T := T) rfl] at h
    simp only [List.map_cons, List.map_nil] at h
    rw [Polynomial.eval_mul, Polynomial.eval_C, hh, hh, show l'.length = l.length from rfl]
    rw [show Matrix.trace (bentProd i j t l') = c * Matrix.trace (bentProd i j t l) from h]
    ring
  have hinf : ({t : ℂ | ‖t‖ = 1}).Infinite := by
    have : Infinite (Set.Ioo (0 : ℝ) 1) := (Set.Ioo_infinite zero_lt_one).to_subtype
    refine Set.infinite_of_injective_forall_mem (f := fun s : Set.Ioo (0 : ℝ) 1 =>
      Complex.exp ((s : ℝ) * Complex.I)) (fun s u hsu => ?_) fun s =>
        Complex.norm_exp_ofReal_mul_I _
    have h := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := (s : ℝ) * Complex.I)
      (y := (u : ℝ) * Complex.I) (by simp; linarith [Real.pi_pos, s.2.1])
      (by simp; linarith [Real.two_le_pi, s.2.2]) (by simp; linarith [Real.pi_pos, u.2.1])
      (by simp; linarith [Real.two_le_pi, u.2.2]) hsu
    exact Subtype.ext (by simpa using h)
  have heq := congrArg (fun P => P.coeff 4) (Polynomial.eq_of_infinite_eval_eq _ _ (hinf.mono hev))
  simp only [Polynomial.coeff_C_mul] at heq
  have e1 := coeff_trace_bendWord i j hij ((σA a').1, (σB b').1) []
  have e0 := coeff_trace_bendWord i j hij ((σA a).1, (σB b).1) []
  simp only [List.length_singleton, mul_one, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil] at e1 e0
  rwa [show (Matrix.trace (bendWord i j l')).coeff 4 = _ from e1,
    show (Matrix.trace (bendWord i j l)).coeff 4 = _ from e0] at heq

end Bend

end LowDimensionalTopology.SUnKernel
