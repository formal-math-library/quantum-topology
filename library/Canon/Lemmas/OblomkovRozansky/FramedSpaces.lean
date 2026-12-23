/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.CopyMap
import Canon.OblomkovRozansky.ClosureRestriction

/-!
# Configurations with a framing vector and their gauge sections

The configurations of Oblomkov and Rozansky with one more vector, on which `G × T_sc` acts by
`(h, λ, μ) v = λ h v`, and the sections `g₁ = g₂ = 1` in those of two copies, cut out further by
equations on the lower entries of `X` and on the entries of `Y₁ - Y₂`, with the action of the
diagonal Borel subgroup.  The closure of a factorization lives on the section where all these lower
entries vanish, the trace of its two frames on the one where `Y₁ = Y₂`.

## Main definitions

* `OblomkovRozansky.framedSpace n ℓ`: the configurations with a vector.
* `MatrixFactorization.BorelSpace.sectionSpace`: a stable set of points with a smaller group.
* `OblomkovRozansky.gaugeSpace`: the sections.
-/

noncomputable section

open Matrix MatrixFactorization
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization.BorelSpace

variable {n ℓ ℓ' : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)}

/-- The data of a section: a smaller group mapping to the group of a space and a closed set of points
stable under it. -/
structure SectionData (R₀' : Subalgebra ℂ (G' → ℂ)) (S : BorelSpace G R₀ n ℓ) (ℓ' : ℕ) where
  /-- The copy of the smaller group that acts as a copy of the larger. -/
  copies : Fin ℓ → Fin ℓ'
  /-- The part in the strongly acting group. -/
  groupPart : EquivGroup G' n ℓ' →* G
  algebraic : IsAlgebraicMonoid R₀' := by exact isAlgebraicMonoid_of_finite
  regular_inv : ∀ a ∈ R₀', (fun g => a g⁻¹) ∈ R₀'
  groupPart_regular : ∀ a ∈ R₀, (fun h => a (groupPart h)) ∈ equivGroupRing R₀' n ℓ'
  /-- The points. -/
  carrier : Set S.Point
  closed : ∀ z, (∀ a ∈ S.ring, (∀ y ∈ carrier, a y = 0) → a z = 0) → z ∈ carrier
  stable : ∀ (h : EquivGroup G' n ℓ'), ∀ z ∈ carrier,
    ((groupPart h, fun k => h.2.1 (copies k), h.2.2) : EquivGroup G n ℓ) • z ∈ carrier

variable {S : BorelSpace G R₀ n ℓ} (D : SectionData R₀' S ℓ')

/-- The homomorphism of groups of a section. -/
def SectionData.groupHom : EquivGroup G' n ℓ' →* EquivGroup G n ℓ where
  toFun h := (D.groupPart h, fun k => h.2.1 (D.copies k), h.2.2)
  map_one' := Prod.ext (map_one D.groupPart) rfl
  map_mul' g h := Prod.ext (map_mul D.groupPart g h) rfl

instance SectionData.instMulAction : MulAction (EquivGroup G' n ℓ') D.carrier where
  smul h z := ⟨D.groupHom h • z.1, D.stable h z.1 z.2⟩
  one_smul z := Subtype.ext (show D.groupHom 1 • z.1 = z.1 by rw [map_one, one_smul])
  mul_smul g h z := Subtype.ext
    (show D.groupHom (g * h) • z.1 = D.groupHom g • D.groupHom h • z.1 by rw [map_mul, mul_smul])

theorem SectionData.smul_val (h : EquivGroup G' n ℓ') (z : D.carrier) :
    (h • z).1 = D.groupHom h • z.1 :=
  rfl

theorem SectionData.groupHom_regular {a : EquivGroup G n ℓ → ℂ}
    (ha : a ∈ equivGroupRing R₀ n ℓ) :
    (fun h => a (D.groupHom h)) ∈ equivGroupRing R₀' n ℓ' := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨a, ha, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hx
    · exact D.groupPart_regular a ha
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(D.copies p.1, p.2), rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(D.copies p.1, p.2), rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hx with rfl | rfl | rfl | rfl <;> simp [SectionData.groupHom]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- Restriction of functions to a section. -/
def SectionData.restriction : (S.Point → ℂ) →ₐ[ℂ] (D.carrier → ℂ) :=
  AlgHom.mk' { toFun := fun a z => a z.1, map_one' := rfl, map_mul' := fun _ _ => rfl,
               map_zero' := rfl, map_add' := fun _ _ => rfl } fun _ _ => rfl

/-- A section as a space, with the restrictions of the regular functions. -/
@[reducible]
def sectionSpace : BorelSpace G' R₀' n ℓ' where
  Point := D.carrier
  ring := S.ring.map D.restriction
  variety := S.variety.restrict Subtype.val_injective (fun _ => Iff.rfl) fun z h =>
    ⟨⟨z, D.closed z fun a ha h0 => h a ha fun y => h0 y y.2⟩, rfl⟩
  algebraic := D.algebraic
  regular_inv := D.regular_inv
  regular_smul := by
    rintro a ⟨b, hb, rfl⟩
    suffices ∀ f ∈ prodRing (equivGroupRing R₀ n ℓ) S.ring,
        (fun p : EquivGroup G' n ℓ' × D.carrier => f (D.groupHom p.1, p.2.1)) ∈
          prodRing (equivGroupRing R₀' n ℓ') (S.ring.map D.restriction) from
      this _ (S.regular_smul b hb)
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · exact fst_mem_prodRing (D.groupHom_regular hc)
      · exact snd_mem_prodRing
          (show (fun z : D.carrier => c z.1) ∈ S.ring.map D.restriction from ⟨c, hc, rfl⟩)
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The inclusion of a section. -/
def sectionMap : CopyMap (sectionSpace D) S where
  toFun := Subtype.val
  copies := D.copies
  groupPart := D.groupPart
  groupPart_regular := D.groupPart_regular
  regular a ha := ⟨a, ha, rfl⟩
  map_smul _ _ := rfl

/-- The composite of two maps with copies. -/
def CopyMap.comp {G'' : Type} [Group G''] {R₀'' : Subalgebra ℂ (G'' → ℂ)} {ℓ'' : ℕ}
    {S' : BorelSpace G' R₀' n ℓ'} {S'' : BorelSpace G'' R₀'' n ℓ''} (φ : CopyMap S' S)
    (ψ : CopyMap S'' S') : CopyMap S'' S where
  toFun := φ.toFun ∘ ψ.toFun
  copies := ψ.copies ∘ φ.copies
  groupPart := φ.groupPart.comp ψ.groupHom
  groupPart_regular a ha := ψ.groupHom_regular (φ.groupPart_regular a ha)
  regular a ha := ψ.regular _ (φ.regular a ha)
  map_smul h z := by
    rw [Function.comp_apply, ψ.toFun_smul, φ.toFun_smul]
    rfl

end MatrixFactorization.BorelSpace

namespace OblomkovRozansky

open BorelSpace
open FreeTriple (matrixPart)

variable {n ℓ : ℕ}

/-- A configuration and a vector. -/
@[ext]
structure FramedPoint (n ℓ : ℕ) where
  /-- The configuration. -/
  config : ConfigPoint n ℓ
  /-- The vector. -/
  v : Fin n → ℂ

instance : SMul (EquivGroup (GL (Fin n) ℂ) n ℓ) (FramedPoint n ℓ) where
  smul s z := ⟨s • z.config, (s.2.2.1 : ℂ) • s.1.val *ᵥ z.v⟩

theorem smul_config (s : EquivGroup (GL (Fin n) ℂ) n ℓ) (z : FramedPoint n ℓ) :
    (s • z).config = s • z.config :=
  rfl

theorem smul_v (s : EquivGroup (GL (Fin n) ℂ) n ℓ) (z : FramedPoint n ℓ) :
    (s • z).v = (s.2.2.1 : ℂ) • s.1.val *ᵥ z.v :=
  rfl

instance : MulAction (EquivGroup (GL (Fin n) ℂ) n ℓ) (FramedPoint n ℓ) where
  one_smul z := by ext1 <;> simp [smul_config, smul_v]
  mul_smul s t z := by
    ext1
    · exact mul_smul s t z.config
    · simp [smul_v, mulVec_smul, smul_smul, mulVec_mulVec]

/-- The regular functions: those of the configuration and the polynomials in the vector. -/
def framedRing (n ℓ : ℕ) : Subalgebra ℂ (FramedPoint n ℓ → ℂ) :=
  Algebra.adjoin ℂ ((fun a z => a z.config) '' (configRing n ℓ : Set (ConfigPoint n ℓ → ℂ)) ∪
    Set.range fun (i : Fin n) z => z.v i)

theorem config_mem_framedRing {a : ConfigPoint n ℓ → ℂ} (ha : a ∈ configRing n ℓ) :
    (fun z : FramedPoint n ℓ => a z.config) ∈ framedRing n ℓ :=
  Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)

theorem v_mem_framedRing (i : Fin n) : (fun z : FramedPoint n ℓ => z.v i) ∈ framedRing n ℓ :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

/-- The configurations with a vector are an affine variety. -/
theorem isCoordinateRing_framedRing : IsCoordinateRing (framedRing n ℓ) := by
  refine isCoordinateRing_configRing.adjoin_union FramedPoint.config (Set.finite_range _)
    (fun z z' h h' => FramedPoint.ext h (funext fun i => h' _ ⟨i, rfl⟩)) fun χ z _ =>
      ⟨⟨z, fun i => χ ⟨_, v_mem_framedRing i⟩⟩, rfl, ?_⟩
  rintro _ ⟨i, rfl⟩
  rfl

theorem framedRing_smul {a : FramedPoint n ℓ → ℂ} (ha : a ∈ framedRing n ℓ) :
    (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × FramedPoint n ℓ => a (p.1 • p.2)) ∈
      prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ) (framedRing n ℓ) := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨b, hb, rfl⟩ | ⟨i, rfl⟩
    · suffices ∀ f ∈ prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ) (configRing n ℓ),
          (fun p : EquivGroup (GL (Fin n) ℂ) n ℓ × FramedPoint n ℓ => f (p.1, p.2.config)) ∈
            prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ) (framedRing n ℓ) from
        this _ (configRing_smul hb)
      intro f hf
      induction hf using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
        · exact fst_mem_prodRing hc
        · exact snd_mem_prodRing (config_mem_framedRing hc)
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · have hl : (fun h : EquivGroup (GL (Fin n) ℂ) n ℓ => (h.2.2.1 : ℂ)) ∈
          equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ :=
        Algebra.subset_adjoin (Or.inr (by simp))
      have hh : ∀ j, (fun h : EquivGroup (GL (Fin n) ℂ) n ℓ => h.1.val i j) ∈
          equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ := fun j =>
        Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨fun g => g.val i j,
          Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩), rfl⟩)))
      convert mul_mem (fst_mem_prodRing (R' := framedRing n ℓ) hl)
        (sum_mem (t := Finset.univ) fun (j : Fin n) _ => mul_mem
          (fst_mem_prodRing (R' := framedRing n ℓ) (hh j))
          (snd_mem_prodRing (R := equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ)
            (v_mem_framedRing j))) using 1
      funext p
      simp [smul_v, mulVec, dotProduct, Finset.sum_apply]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The configurations with a vector as a space. -/
abbrev framedSpace (n ℓ : ℕ) :
    BorelSpace (GL (Fin n) ℂ) (regularFunctions (Fin n) ℂ) n ℓ where
  Point := FramedPoint n ℓ
  ring := framedRing n ℓ
  variety := isCoordinateRing_framedRing
  regular_inv := fun _ => regularFunctions_inv_mem
  regular_smul := fun _ => framedRing_smul

theorem fst_mem_equivGroupRing {a : GL (Fin n) ℂ → ℂ} (ha : a ∈ regularFunctions (Fin n) ℂ) :
    (fun h : EquivGroup (GL (Fin n) ℂ) n ℓ => a h.1) ∈
      equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))

/-- Forgetting the vector. -/
def forgetVector (n ℓ : ℕ) : CopyMap (framedSpace n ℓ) (configurationSpace n ℓ) where
  toFun := FramedPoint.config
  copies := id
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular _ := config_mem_framedRing
  map_smul _ _ := rfl

/-- The exchange of the two copies. -/
def framedSwap (n : ℕ) : CopyMap (framedSpace n 2) (framedSpace n 2) where
  toFun z := ⟨⟨z.config.X, fun k => z.config.g (Equiv.swap 0 1 k),
    fun k => z.config.Y (Equiv.swap 0 1 k), fun k => z.config.Y_strict _⟩, z.v⟩
  copies := Equiv.swap 0 1
  groupPart := MonoidHom.fst _ _
  groupPart_regular _ := fst_mem_equivGroupRing
  regular a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨b, hb, rfl⟩ | ⟨i, rfl⟩
      · induction hb using Algebra.adjoin_induction with
        | mem y hy =>
          rcases hy with ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
          · exact config_mem_framedRing (X_mem_configRing q.1 q.2)
          · exact config_mem_framedRing (g_mem_configRing _ q.2.1 q.2.2)
          · exact config_mem_framedRing (detInv_mem_configRing _)
          · exact config_mem_framedRing (Y_mem_configRing _ q.2.1 q.2.2)
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add x y _ _ hx hy => exact add_mem hx hy
        | mul x y _ _ hx hy => exact mul_mem hx hy
      · exact v_mem_framedRing i
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul _ _ := rfl

/-! ### Gauge sections -/

/-- A set of positions above the diagonal that with a position has the narrower ones inside it. -/
def IsNarrowClosed (A : Finset (Root n 1)) : Prop :=
  ∀ a ∈ A, ∀ b : Root n 1, a.row ≤ b.row → b.col ≤ a.col → b ∈ A

/-- A set of positions above the diagonal that with a position has the wider ones around it. -/
def IsWideClosed (A : Finset (Root n 1)) : Prop :=
  ∀ a ∈ A, ∀ b : Root n 1, b.row ≤ a.row → a.col ≤ b.col → b ∈ A

/-- An entry of `X` below the diagonal. -/
def lowerEntry (a : Root n 1) (z : FramedPoint n 2) : ℂ :=
  z.config.X a.col a.row

/-- An entry of `Y₁ - Y₂` above the diagonal. -/
def upperDifference (a : Root n 1) (z : FramedPoint n 2) : ℂ :=
  (z.config.Y 0 - z.config.Y 1) a.row a.col

/-- The points with `g₁ = g₂ = 1` at which the lower entries in `Sx` of `X` and the entries in
`Su` of `Y₁ - Y₂` vanish. -/
def gaugeSet (Su Sx : Finset (Root n 1)) : Set (FramedPoint n 2) :=
  {z | z.config.g 0 = 1 ∧ z.config.g 1 = 1 ∧ (∀ a ∈ Su, upperDifference a z = 0) ∧
    ∀ a ∈ Sx, lowerEntry a z = 0}

theorem conj_apply_eq_zero {b : borelSubgroup n} {M : Matrix (Fin n) (Fin n) ℂ} {i j : Fin n}
    (h : ∀ p q, i ≤ p → q ≤ j → M p q = 0) :
    ((b : GL (Fin n) ℂ).val * M * ((b : GL (Fin n) ℂ)⁻¹).val) i j = 0 := by
  have hb : BlockTriangular (b : GL (Fin n) ℂ).val id := b.2
  have hb' : BlockTriangular (((b⁻¹ : borelSubgroup n) : GL (Fin n) ℂ)).val id := (b⁻¹).2
  rw [Subgroup.coe_inv] at hb'
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hp : p < i
  · simp [hb hp]
  by_cases hq : j < q
  · simp [hb' hq]
  simp [h p q (not_lt.1 hp) (not_lt.1 hq)]

theorem gaugeSet_stable {Su Sx : Finset (Root n 1)} (hu : IsNarrowClosed Su)
    (hx : IsWideClosed Sx) (h : EquivGroup Unit n 1) {z : FramedPoint n 2}
    (hz : z ∈ gaugeSet Su Sx) :
    ((matrixPart h, fun _ => h.2.1 0, h.2.2) : EquivGroup (GL (Fin n) ℂ) n 2) • z ∈
      gaugeSet Su Sx := by
  obtain ⟨hg0, hg1, hzu, hzx⟩ := hz
  refine ⟨?_, ?_, fun a ha => ?_, fun a ha => ?_⟩
  · simp [smul_config, smul_g, hg0, matrixPart]
  · simp [smul_config, smul_g, hg1, matrixPart]
  · simp only [upperDifference, smul_config, smul_Y, ← smul_sub, ← Matrix.sub_mul,
      ← Matrix.mul_sub, Matrix.smul_apply, smul_eq_mul, mul_eq_zero]
    refine Or.inr (conj_apply_eq_zero fun p q hp hq => ?_)
    by_cases hpq : p < q
    · exact hzu _ (hu a ha ⟨0, p, q, hpq⟩ hp hq)
    · simp [z.config.Y_strict _ p q (not_lt.1 hpq)]
  · simp only [lowerEntry, smul_config, smul_X, Matrix.smul_apply, smul_eq_mul, mul_eq_zero]
    refine Or.inr (conj_apply_eq_zero (b := h.2.1 0) fun p q hp hq => ?_)
    exact hzx _ (hx a ha ⟨0, q, p, lt_of_le_of_lt hq (lt_of_lt_of_le a.row_lt_col hp)⟩ hq hp)

/-- A gauge section is closed. -/
theorem gaugeSet_closed (Su Sx : Finset (Root n 1)) (z : FramedPoint n 2)
    (h : ∀ a ∈ framedRing n 2, (∀ y ∈ gaugeSet Su Sx, a y = 0) → a z = 0) :
    z ∈ gaugeSet Su Sx := by
  have hg (k : Fin 2) (hk : ∀ y ∈ gaugeSet Su Sx, y.config.g k = 1) : z.config.g k = 1 :=
    Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (h
      (fun y => (y.config.g k).val i j - (1 : Matrix (Fin n) (Fin n) ℂ) i j)
      (sub_mem (config_mem_framedRing (g_mem_configRing k i j)) (Subalgebra.algebraMap_mem _ _))
      fun y hy => by simp [hk y hy]))
  exact ⟨hg 0 fun _ hy => hy.1, hg 1 fun _ hy => hy.2.1,
    fun a ha => h _ (config_mem_framedRing (sub_mem (Y_mem_configRing 0 a.row a.col)
      (Y_mem_configRing 1 a.row a.col))) fun _ hy => hy.2.2.1 a ha,
    fun a ha => h _ (config_mem_framedRing (X_mem_configRing a.col a.row)) fun _ hy => hy.2.2.2 a ha⟩

/-- The data of a gauge section. -/
@[reducible]
def gaugeData (Su Sx : Finset (Root n 1)) (hu : IsNarrowClosed Su) (hx : IsWideClosed Sx) :
    SectionData unitFunctions (framedSpace n 2) 1 where
  copies _ := 0
  groupPart :=
    { toFun := fun h => matrixPart h
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  regular_inv := fun _ _ => Algebra.mem_top
  groupPart_regular a ha := comp_closureHom_mem
    (a := fun h : EquivGroup (GL (Fin n) ℂ) n 2 => a h.1) (fst_mem_equivGroupRing ha)
  carrier := gaugeSet Su Sx
  closed := gaugeSet_closed Su Sx
  stable h _ hz := gaugeSet_stable hu hx h hz

/-- The section `g₁ = g₂ = 1` cut out by some lower entries of `X` and some entries of
`Y₁ - Y₂`. -/
abbrev gaugeSpace (Su Sx : Finset (Root n 1)) (hu : IsNarrowClosed Su) (hx : IsWideClosed Sx) :
    BorelSpace Unit unitFunctions n 1 :=
  sectionSpace (gaugeData Su Sx hu hx)

/-- The inclusion of a gauge section into the configurations. -/
def gaugeMap (Su Sx : Finset (Root n 1)) (hu : IsNarrowClosed Su) (hx : IsWideClosed Sx) :
    CopyMap (gaugeSpace Su Sx hu hx) (configurationSpace n 2) :=
  (forgetVector n 2).comp (sectionMap (gaugeData Su Sx hu hx))

/-- On a gauge section the potential pairs the lower entries of `X` with those of `Y₁ - Y₂`. -/
theorem potential_gaugeSet {Su Sx : Finset (Root n 1)} {z : FramedPoint n 2}
    (hz : z ∈ gaugeSet Su Sx) :
    potential n z.config = ∑ a : Root n 1, lowerEntry a z * upperDifference a z := by
  obtain ⟨hg0, hg1, -, -⟩ := hz
  simp only [potential, hg0, hg1, inv_one, Units.val_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, lowerEntry, upperDifference]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => (a.col, a.row)) (fun _ _ _ => by simp)
    (fun a _ _ b _ _ e => ?_) (fun p _ hp => ?_) fun _ _ _ => rfl
  · obtain ⟨h₁, h₂⟩ := Prod.mk.injEq .. ▸ e
    exact Root.ext' (Subsingleton.elim _ _) h₂ h₁
  · have hlt : p.2 < p.1 := by
      by_contra h
      exact hp (by simp [z.config.Y_strict _ p.2 p.1 (not_lt.1 h)])
    exact ⟨⟨0, p.2, p.1, hlt⟩, Finset.mem_univ _, hp, rfl⟩

end OblomkovRozansky
