/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FactorisationCech
import Canon.Lemmas.OblomkovRozansky.FramedSpaces

/-!
# Word minors in the two frames of a framed configuration

A framed configuration `(X, g₁, Y₁, g₂, Y₂, v)` reads in either frame as a pair of matrices and a
vector.  The products of the corner minors of their word matrices are fixed by `G` and by the root
subgroups and semi-invariant for the torus, so each frame has a cover by the minors of the charts
of the free flag Hilbert scheme.

## Main definitions

* `OblomkovRozansky.frameMinor k w`: such a product.
* `OblomkovRozansky.frameCover k`: the cover of a frame.
* `OblomkovRozansky.bothFrames`: the union of the two covers.
* `MatrixFactorization.BorelSpace.CoverFamily.pull`: a cover carried along a map with copies.
-/

noncomputable section

open Matrix
open LinearAlgebraicGroup (regularFunctions)

namespace MatrixFactorization.BorelSpace

variable {n ℓ ℓ' : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)} {S' : BorelSpace G' R₀' n ℓ'} {S : BorelSpace G R₀ n ℓ}

namespace CopyMap

variable (φ : CopyMap S' S)

/-- The map of tori. -/
def torusHom : ScaledTorus n ℓ' →* ScaledTorus n ℓ where
  toFun s := (fun k => s.1 (φ.copies k), s.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A function fixed by `G` and the root subgroups is still so after composing with a map with
copies. -/
theorem comp_mem_rootInvariants {a : S.Point → ℂ} (ha : a ∈ S.rootInvariants) :
    (fun z => a (φ.toFun z)) ∈ S'.rootInvariants := by
  have hG : ∀ (g : G) (w : S.Point), a (((g, 1, 1) : EquivGroup G n ℓ) • w) = a w :=
    ha.1.2
  refine ⟨⟨φ.regular a ha.1.1, fun g z => ?_⟩, fun r t z => ?_⟩
  · show a (φ.toFun _) = _
    rw [φ.toFun_smul]
    exact hG _ _
  · show a (φ.toFun _) = _
    rw [φ.toFun_smul, φ.groupHom_rootSubgroup, mul_smul]
    generalize (Finset.univ.filter fun k => φ.copies k = r.copy) = K
    have hK : ∀ w, a ((diagonalRoot K r t : EquivGroup G n ℓ) • w) = a w := by
      induction K using Finset.induction with
      | empty =>
        intro w
        rw [show (diagonalRoot ∅ r t : EquivGroup G n ℓ) = 1 from
          Prod.ext rfl (Prod.ext (funext fun _ => by simp [diagonalRoot]) rfl), one_smul]
      | insert k K hk ih =>
        intro w
        rw [diagonalRoot_insert hk, mul_smul, ha.2, ih]
    rw [hK]
    exact hG _ _

end CopyMap

/-- A cover carried along a map with copies. -/
def CoverFamily.pull {ι : Type} (φ : CopyMap S' S) (c : S.CoverFamily ι) : S'.CoverFamily ι where
  fn i := ⟨fun z => (c.fn i : S.Point → ℂ) (φ.toFun z), φ.comp_mem_rootInvariants (c.fn i).2⟩
  weight i := (c.weight i).comp φ.torusHom
  fn_smul i s z := by
    have hG : ∀ (g : G) (w : S.Point), (c.fn i : S.Point → ℂ)
        (((g, 1, 1) : EquivGroup G n ℓ) • w) = (c.fn i : S.Point → ℂ) w := (c.fn i).2.1.2
    show (c.fn i : S.Point → ℂ) (φ.toFun _) = _
    rw [φ.toFun_smul, map_inv,
      show φ.groupHom (torusIncl G' n ℓ' s) =
        (φ.groupPart (torusIncl G' n ℓ' s), 1, 1) * torusIncl G n ℓ (φ.torusHom s) from
        Prod.ext (by simp [CopyMap.groupHom, torusIncl, strongIncl])
          (Prod.ext (funext fun k => by
              simp [CopyMap.groupHom, CopyMap.torusHom, torusIncl, strongIncl])
            (by simp [CopyMap.groupHom, CopyMap.torusHom, torusIncl, strongIncl])),
      _root_.mul_inv_rev, mul_smul, c.fn_smul,
      show ((φ.groupPart (torusIncl G' n ℓ' s), 1, 1) : EquivGroup G n ℓ)⁻¹ =
        ((φ.groupPart (torusIncl G' n ℓ' s))⁻¹, 1, 1) by simp, hG]
    rfl

end MatrixFactorization.BorelSpace

namespace OblomkovRozansky

open MatrixFactorization BorelSpace

variable {n : ℕ}

/-- The two matrices of a framed configuration in a frame. -/
def framePair (k : Fin 2) (z : FramedPoint n 2) : Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
  ![((z.config.g k)⁻¹).val * z.config.X * (z.config.g k).val, z.config.Y k]

/-- The vector of a framed configuration in a frame. -/
def frameVec (k : Fin 2) (z : FramedPoint n 2) : Fin n → ℂ :=
  ((z.config.g k)⁻¹).val *ᵥ z.v

/-- The factors by which the torus of scalings changes the two matrices. -/
def frameScale (c : ℂˣ × ℂˣ) : Fin 2 → ℂˣ :=
  ![c.1⁻¹ ^ 2, c.1 ^ 2 * c.2 ^ 2]

/-- These factors as scalars. -/
abbrev frameFactor (c : ℂˣ × ℂˣ) (a : Fin 2) : ℂ :=
  (frameScale c a : ℂ)

theorem framePair_smul (s : EquivGroup (GL (Fin n) ℂ) n 2) (k : Fin 2) (z : FramedPoint n 2) :
    framePair k (s • z) =
      fun a => frameFactor s.2.2 a • conj (s.2.1 k : GL (Fin n) ℂ) (framePair k z) a := by
  funext a
  fin_cases a
  · simp [framePair, frameFactor, frameScale, conj, smul_config, smul_X, smul_g, Matrix.mul_assoc,
      _root_.mul_inv_rev]
  · simp [framePair, frameFactor, frameScale, conj, smul_config, smul_Y]

theorem frameVec_smul (s : EquivGroup (GL (Fin n) ℂ) n 2) (k : Fin 2) (z : FramedPoint n 2) :
    frameVec k (s • z) =
      (s.2.2.1 : ℂ) • (s.2.1 k : GL (Fin n) ℂ).val *ᵥ frameVec k z := by
  simp [frameVec, smul_config, smul_g, smul_v, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc]

/-- The product of the corner minors of a tuple of words read in a frame. -/
def frameMinorFun (k : Fin 2) (w : Fin n → List (Fin 2)) (z : FramedPoint n 2) : ℂ :=
  cornerMinors (wordMatrix (framePair k z) (frameVec k z) w)

theorem frameMinorFun_mem (k : Fin 2) (w : Fin n → List (Fin 2)) :
    frameMinorFun k w ∈ framedRing n 2 := by
  have hg : ∀ i j, (fun z : FramedPoint n 2 => (z.config.g k).val i j) ∈ framedRing n 2 :=
    fun i j => config_mem_framedRing (g_mem_configRing k i j)
  have hgi : ∀ i j, (fun z : FramedPoint n 2 => ((z.config.g k)⁻¹).val i j) ∈ framedRing n 2 :=
    fun i j => by
      simpa [Matrix.coe_units_inv] using
        matrixInv_mem hg (config_mem_framedRing (detInv_mem_configRing k)) i j
  have hZ : ∀ a i j, (fun z => framePair k z a i j) ∈ framedRing n 2 := fun a i j => by
    fin_cases a
    · exact matrixMul_mem (matrixMul_mem hgi fun i j =>
        config_mem_framedRing (X_mem_configRing i j)) hg i j
    · exact config_mem_framedRing (Y_mem_configRing k i j)
  have hv : ∀ i, (fun z => frameVec k z i) ∈ framedRing n 2 := fun i => by
    convert sum_mem (t := Finset.univ) fun (j : Fin n) _ =>
      mul_mem (hgi i j) (v_mem_framedRing j) using 1
    funext z
    simp [frameVec, mulVec, dotProduct, Finset.sum_apply]
  convert (cornerMinors (wordMatrix
    (fun a => Matrix.of fun i j => (⟨_, hZ a i j⟩ : framedRing n 2))
    (fun i => (⟨_, hv i⟩ : framedRing n 2)) w)).2 using 1
  funext z
  exact cornerMinors_wordMatrix_map
    (((Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp (framedRing n 2).val : framedRing n 2 →ₐ[ℂ] ℂ) :
      framedRing n 2 →+* ℂ)
    (Z := fun a => Matrix.of fun i j => (⟨_, hZ a i j⟩ : framedRing n 2))
    (v := fun i => (⟨_, hv i⟩ : framedRing n 2)) w

/-- The scalar by which a frame minor changes. -/
def frameFactorProd (k : Fin 2) (w : Fin n → List (Fin 2))
    (s : EquivGroup (GL (Fin n) ℂ) n 2) : ℂ :=
  (∏ i, ∏ r ∈ Finset.Ici i, (s.2.2.1 : ℂ) * ((w r).map (frameFactor s.2.2)).prod) *
    ∏ i, ∏ r ∈ Finset.Ici i, (s.2.1 k : GL (Fin n) ℂ).val r r

theorem frameMinorFun_smul (k : Fin 2) (w : Fin n → List (Fin 2))
    (s : EquivGroup (GL (Fin n) ℂ) n 2) (z : FramedPoint n 2) :
    frameMinorFun k w (s • z) = frameFactorProd k w s * frameMinorFun k w z := by
  rw [frameMinorFun, frameMinorFun, framePair_smul, frameVec_smul, cornerMinors_wordMatrix_smul,
    cornerMinors_wordMatrix_conj (g := (s.2.1 k : GL (Fin n) ℂ)) (s.2.1 k).2, frameFactorProd,
    mul_assoc]

theorem frameFactorProd_eq_one (k : Fin 2) (w : Fin n → List (Fin 2))
    {s : EquivGroup (GL (Fin n) ℂ) n 2} (hs : s.2.2 = 1)
    (hd : ∀ j, (s.2.1 k : GL (Fin n) ℂ).val j j = 1) : frameFactorProd k w s = 1 := by
  have h : frameFactor (1 : ℂˣ × ℂˣ) = fun _ => 1 := by
    funext a
    fin_cases a <;> simp [frameScale]
  simp [frameFactorProd, hs, hd, h]

/-- A frame minor as a function fixed by `G` and the root subgroups. -/
def frameMinor (k : Fin 2) (w : Fin n → List (Fin 2)) : (framedSpace n 2).rootInvariants :=
  ⟨frameMinorFun k w, ⟨frameMinorFun_mem k w, fun g z => by
    rw [frameMinorFun_smul, frameFactorProd_eq_one k w rfl fun _ => by simp, one_mul]⟩,
    fun r t z => by
      rw [frameMinorFun_smul, frameFactorProd_eq_one k w rfl fun j => ?_, one_mul]
      by_cases hk : k = r.copy
      · subst hk
        simpa [rootSubgroup, borelTransvection, Matrix.transvection, Matrix.single_apply] using
          fun h h' => absurd (h.trans h'.symm) r.row_lt_col.ne
      · simp [rootSubgroup, hk]⟩

/-- The character by which the torus changes a frame minor. -/
def frameWeight (k : Fin 2) (w : Fin n → List (Fin 2)) : ScaledTorus n 2 →* ℂˣ where
  toFun s := (∏ i, ∏ r ∈ Finset.Ici i, s.2.1⁻¹ * ((w r).map (frameScale s.2⁻¹)).prod) *
    ∏ i, ∏ r ∈ Finset.Ici i, (s.1 k r)⁻¹
  map_one' := by
    have h : frameScale (1 : ℂˣ × ℂˣ) = fun _ => 1 := by
      funext a
      fin_cases a <;> simp [frameScale]
    simp [h]
  map_mul' s s' := by
    have h : frameScale (s.2⁻¹ * s'.2⁻¹) = fun a => frameScale s.2⁻¹ a * frameScale s'.2⁻¹ a := by
      funext a
      fin_cases a <;> simp [frameScale, mul_pow, mul_comm, mul_left_comm, mul_assoc]
    simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, mul_inv, h, List.prod_map_mul,
      Finset.prod_mul_distrib]
    ac_rfl

/-- The cover by the chart minors of a frame. -/
def frameCover (k : Fin 2) : (framedSpace n 2).CoverFamily (ChartIndex n) where
  fn w := frameMinor k (ofLex w.1)
  weight w := frameWeight k (ofLex w.1)
  fn_smul w s z := by
    show frameMinorFun k (ofLex w.1) _ = _
    rw [frameMinorFun_smul, ← map_inv]
    congr 1
    have h : ∀ t : ScaledTorus n 2, frameFactorProd k (ofLex w.1) (torusIncl (GL (Fin n) ℂ) n 2 t) =
        ((∏ i, ∏ r ∈ Finset.Ici i, t.2.1 * ((ofLex w.1 r).map (frameScale t.2)).prod) *
          ∏ i, ∏ r ∈ Finset.Ici i, t.1 k r : ℂˣ) := fun t => by
      rw [Units.val_mul, frameFactorProd]
      simp only [Units.coe_prod, Units.val_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun r _ => congrArg _ ?_
        rw [← Units.coeHom_apply, map_list_prod, List.map_map]
        rfl
      · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun r _ => ?_
        simp [torusIncl, strongIncl, borelDiag]
    exact h s⁻¹

/-- The union of the covers of the two frames. -/
def bothFrames (n : ℕ) : (framedSpace n 2).CoverFamily (Fin 2 ×ₗ ChartIndex n) where
  fn i := (frameCover (ofLex i).1).fn (ofLex i).2
  weight i := (frameCover (ofLex i).1).weight (ofLex i).2
  fn_smul i := (frameCover (ofLex i).1).fn_smul (ofLex i).2

end OblomkovRozansky
