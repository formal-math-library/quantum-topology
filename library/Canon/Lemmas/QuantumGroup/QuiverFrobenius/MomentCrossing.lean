/-
The moment matrices of an arrow move its matrices across the braiding.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.BraidingQuiver
import Canon.Lemmas.ChainFactorization.QuiverMomentMap

/-!
# The moment map equation of one arrow

The moment matrix `μ` at a vertex `v` of an arrow satisfies `μ₁ Ř P₁ Ř⁻¹ = Ř⁻¹ P₁ Ř μ₁` for both
matrices `P` of the arrow.

* `QuantumGroup.QuiverFrobenius.Crosses`: this equation.
* `QuantumGroup.QuiverFrobenius.crosses_arrowMoment`: the moment matrices satisfy it.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B]

section Vertices

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The moment map equation between the matrix `φ` at `v` and a matrix `P`. -/
def Crosses {v r c : V} (φ : Matrix (Fin (d v)) (Fin (d v)) B)
    (P : Matrix (Fin (d r)) (Fin (d c)) B) : Prop :=
  legOne φ (d r) * (stdBraiding B q d).conj v P =
    (stdBraiding B q d).symm.conj v P * legOne φ (d c)

variable {q} {v r c : V} {φ : Matrix (Fin (d v)) (Fin (d v)) B}
  {P : Matrix (Fin (d r)) (Fin (d c)) B}

theorem Crosses.mul {c' : V} {P' : Matrix (Fin (d c)) (Fin (d c')) B} (h : Crosses q φ P)
    (h' : Crosses q φ P') : Crosses q φ (P * P') := by
  unfold Crosses at h h' ⊢
  rw [Braiding.conj_mul, Braiding.conj_mul, ← Matrix.mul_assoc, h, Matrix.mul_assoc, h',
    Matrix.mul_assoc]

theorem crosses_one (w : V) : Crosses q φ (1 : Matrix (Fin (d w)) (Fin (d w)) B) := by
  simp only [Crosses, Braiding.conj_one, Matrix.mul_one, Matrix.one_mul]

theorem Crosses.one_add_smul {P : Matrix (Fin (d r)) (Fin (d r)) B} (h : Crosses q φ P) (a : k) :
    Crosses q φ (1 + a • P) := by
  unfold Crosses Braiding.conj at h ⊢
  simp only [Braiding.symm, legOne_one_add_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Braiding.hom_inv, Braiding.inv_hom] at h ⊢
  rw [h, Matrix.one_mul]

theorem Crosses.inv {P P' : Matrix (Fin (d r)) (Fin (d r)) B} (h : Crosses q φ P)
    (h₁ : P * P' = 1) (h₂ : P' * P = 1) : Crosses q φ P' := by
  unfold Crosses at h ⊢
  calc legOne φ (d r) * (stdBraiding B q d).conj v P'
      = (stdBraiding B q d).symm.conj v P' *
          ((stdBraiding B q d).symm.conj v P * legOne φ (d r)) *
          (stdBraiding B q d).conj v P' := by
        rw [← Matrix.mul_assoc ((stdBraiding B q d).symm.conj v P'), ← Braiding.conj_mul, h₂,
          Braiding.conj_one, Matrix.one_mul]
    _ = _ := by
        rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, ← Braiding.conj_mul, h₁, Braiding.conj_one,
          Matrix.mul_one]

/-- Away from both ends of a matrix the identity crosses it. -/
theorem crosses_one_left (hr : v ≠ r) (hc : v ≠ c) :
    Crosses q (1 : Matrix (Fin (d v)) (Fin (d v)) B) P := by
  simp only [Crosses, legOne_one, Matrix.one_mul, Matrix.mul_one, Braiding.conj, Braiding.symm,
    stdBraiding_hom_ne q hr, stdBraiding_hom_ne q (Ne.symm hc), stdBraiding_inv_ne q hr,
    stdBraiding_inv_ne q (Ne.symm hc)]

/-- Reading a matrix at equal vertices does not change the equation. -/
theorem Crosses.of_cast {P : Matrix (Fin (d r)) (Fin (d c)) B} (e : r = c)
    (h : Crosses q φ (P.submatrix id (Fin.cast (congrArg d e)))) : Crosses q φ P := by
  subst e
  exact h

/-- Reading a matrix at equal vertices does not change the equation. -/
theorem Crosses.of_cast_left {P : Matrix (Fin (d r)) (Fin (d c)) B} (e : c = r)
    (h : Crosses q φ (P.submatrix (Fin.cast (congrArg d e)) id)) : Crosses q φ P := by
  subst e
  exact h

theorem cast_crosses {P : Matrix (Fin (d r)) (Fin (d c)) B} (h : Crosses q φ P) (e : r = c) :
    Crosses q φ (P.submatrix id (Fin.cast (congrArg d e))) := by
  subst e
  exact h

end Vertices

theorem crosses_atVertex {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}
    {q : kˣ} {v x w : Q.I₀} {φ : Matrix (Fin (d v)) (Fin (d v)) B}
    {P : Matrix (Fin (d x)) (Fin (d x)) B} (h : Crosses q φ P) (e : x = w) :
    Crosses q φ (atVertexMatrix e P) := by
  subst e
  exact h

section Edge

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {q} {s t : V}
  {X : Matrix (Fin (d s)) (Fin (d t)) B} {D : Matrix (Fin (d t)) (Fin (d s)) B}
  (h : IsEdgePair q X D) (hst : s ≠ t)

include h hst

/-- At the source `(1 + c X D)⁻¹` crosses both matrices. -/
theorem crosses_source {S : Matrix (Fin (d s)) (Fin (d s)) B}
    (h₁ : (1 + ((q : k) - ↑q⁻¹) • (X * D)) * S = 1)
    (h₂ : S * (1 + ((q : k) - ↑q⁻¹) • (X * D)) = 1) : Crosses q S X ∧ Crosses q S D := by
  have hx := h.momentFactor_x
  have hd := h.momentFactor_d
  set Y := 1 + ((q : k) - ↑q⁻¹) • (X * D)
  rw [rMat21_eq_flip_conj, legTwo_eq_flip] at hx
  rw [rMat21_eq_flip_conj, legTwo_eq_flip] at hd
  have hSY : ∀ n, legOne S n * legOne Y n = 1 := fun n => by rw [← legOne_mul, h₂, legOne_one]
  have hYS : ∀ n, legOne Y n * legOne S n = 1 := fun n => by rw [← legOne_mul, h₁, legOne_one]
  unfold Crosses Braiding.conj
  simp only [Braiding.symm, stdBraiding_hom_self, stdBraiding_inv_self,
    stdBraiding_hom_ne q hst, stdBraiding_hom_ne q hst.symm, stdBraiding_inv_ne q hst,
    stdBraiding_inv_ne q hst.symm]
  simp only [Matrix.mul_assoc, flipMat_cancel] at hx hd ⊢
  constructor
  · have e := congrArg (fun Z => legOne S (d s) * Z * legOne S (d t)) hx
    simp only [Matrix.mul_assoc] at e
    rw [← Matrix.mul_assoc (legOne S (d s)) (legOne Y (d s)), hSY, Matrix.one_mul, hYS,
      Matrix.mul_one] at e
    exact e.symm
  · have e := congrArg (fun Z => legOne S (d t) * Z *
      (flipMat B (d s) (d s) * rMat q (d s) * flipMat B (d s) (d s) * legOne S (d s))) hd
    simp only [Matrix.mul_assoc] at e
    rw [← Matrix.mul_assoc (legOne S (d t)) (legOne Y (d t)), hSY, Matrix.one_mul] at e
    simp only [flipMat_cancel] at e
    rw [← Matrix.mul_assoc (rMat q⁻¹ (d s)) (rMat q (d s)), rMat_inv_mul, Matrix.one_mul,
      flipMat_cancel, hYS, Matrix.mul_one] at e
    exact e.symm

/-- At the target `1 + c D X` crosses both matrices. -/
theorem crosses_target :
    Crosses q (1 + ((q : k) - ↑q⁻¹) • (D * X)) X ∧
      Crosses q (1 + ((q : k) - ↑q⁻¹) • (D * X)) D := by
  set H := (stdBraiding B q d).hom
  set I := (stdBraiding B q d).inv
  set c : k := (q : k) - ↑q⁻¹
  have hHe : ∀ v, H v v = I v v + c • 1 := stdBraiding_hom_eq_inv_add q
  have hIH : ∀ v w, I v w * H w v = 1 := (stdBraiding B q d).inv_hom
  have hHI : ∀ v w, H v w * I w v = 1 := (stdBraiding B q d).hom_inv
  have ht : I t s = H t s := by simp [H, I, stdBraiding_hom_ne q hst.symm,
    stdBraiding_inv_ne q hst.symm]
  have hs : I s t = H s t := by simp [H, I, stdBraiding_hom_ne q hst, stdBraiding_inv_ne q hst]
  have hxx := (exch_iff_braid hst X).1 h.xx
  have hdd := (exch_iff_braid hst.symm D).1 h.dd
  have hdx := (dx_iff_braid hst X D).1 h.dx
  have hx' : legOne X (d s) * H t s * legOne X (d t) * I t t =
      I s s * (legOne X (d s) * H t s * legOne X (d t)) := by
    calc legOne X (d s) * H t s * legOne X (d t) * I t t
        = I s s * (H s s * (legOne X (d s) * H t s * legOne X (d t))) * I t t := by
          rw [← Matrix.mul_assoc (I s s), hIH, Matrix.one_mul]
      _ = _ := by rw [hxx, Matrix.mul_assoc, Matrix.mul_assoc _ (H t t), hHI, Matrix.mul_one]
  have hd' : I t t * (legOne D (d t) * H s t * legOne D (d s)) =
      legOne D (d t) * H s t * legOne D (d s) * I s s := by
    calc I t t * (legOne D (d t) * H s t * legOne D (d s))
        = I t t * (legOne D (d t) * H s t * legOne D (d s) * H s s) * I s s := by
          rw [Matrix.mul_assoc (I t t), Matrix.mul_assoc _ (H s s), hHI, Matrix.mul_one]
      _ = _ := by rw [← hdd, ← Matrix.mul_assoc (I t t), hIH, Matrix.one_mul]
  constructor
  · show legOne (1 + c • (D * X)) (d s) * (H t s * legOne X (d t) * I t t) =
      I t s * legOne X (d t) * H t t * legOne (1 + c • (D * X)) (d t)
    rw [legOne_one_add_smul, legOne_one_add_smul, legOne_mul, legOne_mul, ht, Matrix.add_mul,
      Matrix.one_mul, Matrix.smul_mul]
    calc H t s * legOne X (d t) * I t t +
          c • (legOne D (d s) * legOne X (d s) * (H t s * legOne X (d t) * I t t))
        = H t s * legOne X (d t) * I t t +
            c • (legOne D (d s) * I s s * legOne X (d s) * (H t s * legOne X (d t))) := by
          simp only [Matrix.mul_assoc] at hx' ⊢
          rw [hx']
      _ = H t s * legOne X (d t) * (I t t + c • 1) +
            c • (H t s * legOne X (d t) * H t t * (legOne D (d t) * legOne X (d t))) := by
          rw [hdx]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_add,
            Matrix.mul_smul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (H s t) (H t s),
            show H s t * H t s = 1 by rw [← hs, hIH], Matrix.one_mul]
          abel
      _ = _ := by
          rw [← hHe]
          simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc]
  · show legOne (1 + c • (D * X)) (d t) * (H t t * legOne D (d t) * I s t) =
      I t t * legOne D (d t) * H s t * legOne (1 + c • (D * X)) (d s)
    rw [legOne_one_add_smul, legOne_one_add_smul, legOne_mul, legOne_mul, hs, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_smul]
    symm
    calc I t t * legOne D (d t) * H s t +
          c • (I t t * legOne D (d t) * H s t * (legOne D (d s) * legOne X (d s)))
        = I t t * legOne D (d t) * H s t +
            c • (legOne D (d t) * H s t * (legOne D (d s) * I s s * legOne X (d s))) := by
          simp only [← Matrix.mul_assoc] at hd' ⊢
          rw [hd']
      _ = (I t t + c • 1) * legOne D (d t) * H s t +
            c • (legOne D (d t) * legOne X (d t) * (H t t * legOne D (d t) * H s t)) := by
          rw [hdx]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_add,
            Matrix.smul_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (H s t) (H t s),
            show H s t * H t s = 1 by rw [← hs, hIH], Matrix.one_mul]
          abel
      _ = _ := by
          rw [← hHe]
          simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]

end Edge

section Loop

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {q} {v : V}

/-- The commutator of a loop crosses both matrices of the loop. -/
theorem crosses_loopCommutator (A D : (Matrix (Fin (d v)) (Fin (d v)) B)ˣ)
    (h : IsLoopPair q A.val D.val) :
    Crosses q (D * A⁻¹ * D⁻¹ * A).val A.val ∧ Crosses q (D * A⁻¹ * D⁻¹ * A).val D.val := by
  have haa := Units.ext (u := braidUnit q B (d v) * legUnit A * braidUnit q B (d v) * legUnit A)
    (v := legUnit A * braidUnit q B (d v) * legUnit A * braidUnit q B (d v))
    ((isReflection_iff_braid A.val).1 h.aa)
  have hdd := Units.ext (u := braidUnit q B (d v) * legUnit D * braidUnit q B (d v) * legUnit D)
    (v := legUnit D * braidUnit q B (d v) * legUnit D * braidUnit q B (d v))
    ((isReflection_iff_braid D.val).1 h.dd)
  have hda := Units.ext (u := braidUnit q B (d v) * legUnit D * braidUnit q B (d v) * legUnit A)
    (v := legUnit A * braidUnit q B (d v) * legUnit D * (braidUnit q B (d v))⁻¹) (loop_braid h)
  have key : ∀ M : (Matrix (Fin (d v)) (Fin (d v)) B)ˣ,
      Commute (legUnit M) (braidUnit q B (d v) *
        (legUnit D * (legUnit A)⁻¹ * (legUnit D)⁻¹ * legUnit A) * braidUnit q B (d v)) →
      Crosses q (D * A⁻¹ * D⁻¹ * A).val M.val := by
    intro M hM
    have e : legUnit D * (legUnit A)⁻¹ * (legUnit D)⁻¹ * legUnit A *
        (braidUnit q B (d v) * legUnit M * (braidUnit q B (d v))⁻¹) =
        (braidUnit q B (d v))⁻¹ * legUnit M * braidUnit q B (d v) *
          (legUnit D * (legUnit A)⁻¹ * (legUnit D)⁻¹ * legUnit A) := by
      set b := braidUnit q B (d v)
      set φ := legUnit D * (legUnit A)⁻¹ * (legUnit D)⁻¹ * legUnit A
      calc φ * (b * legUnit M * b⁻¹) = b⁻¹ * (b * φ * b * legUnit M) * b⁻¹ := by group
        _ = b⁻¹ * legUnit M * b * φ := by rw [← hM.eq]; group
    have e' := congrArg Units.val e
    simp only [legUnit, Units.val_mul, Units.inv_mk, ← legOne_mul, braidUnit_val,
      braidUnit_inv_val] at e'
    simpa only [Crosses, Braiding.conj, Braiding.symm, stdBraiding_hom_self, stdBraiding_inv_self,
      Units.val_mul] using e'
  exact ⟨key A (commute_loopCommutator_left haa hda), key D (commute_loopCommutator_right hdd hda)⟩

end Loop

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {q} {G : Q.MatrixFamily d B} {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

/-- **The moment matrix of an arrow crosses both matrices of the arrow.** -/
theorem crosses_arrowMoment (h : IsLocalizedFamily q G Gs Gt) (v : Q.I₀) (e : Q.I₁) :
    Crosses q (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e) (G (.inl e)) ∧
      Crosses q (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e) (G (.inr e)) := by
  have h1 := h.source_mul e
  have h2 := h.mul_source e
  have h3 := h.target_mul e
  have h4 := h.mul_target e
  unfold arrowMoment
  split_ifs with hs ht ht
  · subst hs
    have he : Q.s e = Q.t e := ht.symm
    have cm : ∀ M M' : Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B,
        atVertexMatrix ht M * atVertexMatrix ht M' = atVertexMatrix ht (M * M') := fun M M' =>
      Matrix.submatrix_mul_equiv M M' _ (finCongr (congrArg d ht.symm)) _
    have c1 : atVertexMatrix ht (1 : Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B) = 1 :=
      Matrix.submatrix_one_equiv (finCongr (congrArg d ht.symm))
    let A : (Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)ˣ := ⟨_, Gs e, h1, h2⟩
    let D : (Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)ˣ :=
      ⟨atVertexMatrix ht (targetFactor ((q : k) - ↑q⁻¹) G e), atVertexMatrix ht (Gt e),
        by rw [cm, h3, c1], by rw [cm, h4, c1]⟩
    have hA : A.val = (G (.inl e)).submatrix id (Fin.cast (congrArg d he)) := by
      simp only [A, sourceFactor, dif_pos he]
      rfl
    have hD : D.val = (G (.inr e)).submatrix (Fin.cast (congrArg d he)) id := by
      simp only [D, atVertexMatrix, targetFactor, dif_pos he]
      rfl
    have hc := crosses_loopCommutator A D (by rw [hA, hD]; exact h.loop e he)
    exact ⟨Crosses.of_cast he (hA ▸ hc.1), Crosses.of_cast_left he (hD ▸ hc.2)⟩
  · subst hs
    have he : Q.s e ≠ Q.t e := fun x => ht x.symm
    rw [sourceFactor, dif_neg he] at h1 h2
    exact crosses_source (h.edge e he) he h1 h2
  · subst ht
    have he : Q.s e ≠ Q.t e := hs
    rw [targetFactor, dif_neg he]
    exact crosses_target (h.edge e he) he
  · exact ⟨crosses_one_left (Ne.symm hs) (Ne.symm ht), crosses_one_left (Ne.symm ht) (Ne.symm hs)⟩

/-- The moment matrix of an arrow crosses what is made of its matrices. -/
theorem crosses_arrowMoment_arrowMoment (h : IsLocalizedFamily q G Gs Gt) (v w : Q.I₀)
    (e : Q.I₁) :
    Crosses q (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e)
      (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt w e) := by
  obtain ⟨hX, hD⟩ := crosses_arrowMoment h v e
  have hS : Crosses q (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e)
      (sourceFactor ((q : k) - ↑q⁻¹) G e) := by
    conv => arg 3; unfold sourceFactor
    split_ifs with he
    · exact cast_crosses hX he
    · exact (hX.mul hD).one_add_smul _
  have hT : Crosses q (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e)
      (targetFactor ((q : k) - ↑q⁻¹) G e) := by
    conv => arg 3; unfold targetFactor
    split_ifs with he
    · exact cast_crosses hD he.symm
    · exact (hD.mul hX).one_add_smul _
  have hS' := hS.inv (h.source_mul e) (h.mul_source e)
  have hT' := hT.inv (h.target_mul e) (h.mul_target e)
  conv => arg 3; unfold arrowMoment
  split_ifs with hs ht ht
  · exact (((crosses_atVertex hT ht).mul (crosses_atVertex hS' hs)).mul
      (crosses_atVertex hT' ht)).mul (crosses_atVertex hS hs)
  · exact crosses_atVertex hS' hs
  · exact crosses_atVertex hT ht
  · exact crosses_one _

end QuantumGroup.QuiverFrobenius

end
