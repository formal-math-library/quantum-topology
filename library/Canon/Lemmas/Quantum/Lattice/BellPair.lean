/-
Two qubits in the maximally entangled state, with the Pauli symmetry.
-/
import Canon.Lemmas.Quantum.Lattice.IncludeOp
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.RepresentationTheory.ClockShift
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# The Bell pair

Two qubits, the sites `true` and `false`, form a quasi-local algebra. The vector
`(|00⟩ + |11⟩) / √2` is fixed up to phases by the Pauli matrices acting on both sites at once, it
is cyclic for the operators of one site, and only these commute with the operators of the other
site.

## Main results

* `Quantum.Lattice.BellPair.isQuasiLocalAlgebra`: the two qubits.
* `Quantum.Lattice.BellPair.vec`, `state`: the Bell vector and its functional.
* `Quantum.Lattice.BellPair.flip g`: conjugation by the Pauli matrix of `g` at both sites.
* `Quantum.Lattice.BellPair.apply_flip`: the state is invariant.
* `Quantum.Lattice.BellPair.pauli_mul`: the phases of the Pauli matrices on a set of sites.
-/

open scoped InnerProductSpace ComplexOrder

namespace Quantum.Lattice.BellPair

/-- The operators of the two qubits. -/
abbrev Pair : Type := VolumeOp (fun _ : Bool => 2) Finset.univ

/-- The operators of a set of the two sites inside those of both. -/
noncomputable def embed (X : Finset Bool) : VolumeOp (fun _ : Bool => 2) X →⋆ₐ[ℂ] Pair :=
  includeHom (Finset.subset_univ X)

/-- The configuration with `i` at `true` and `j` at `false`. -/
def conf (i j : Fin 2) : ∀ _ : (Finset.univ : Finset Bool), Fin 2 := fun x => if x.1 then i else j

theorem conf_surjective (u : ∀ _ : (Finset.univ : Finset Bool), Fin 2) :
    u = conf (u ⟨true, Finset.mem_univ _⟩) (u ⟨false, Finset.mem_univ _⟩) := by
  funext ⟨x, hx⟩
  cases x <;> rfl

theorem conf_inj {i j i' j' : Fin 2} : conf i j = conf i' j' ↔ i = i' ∧ j = j' :=
  ⟨fun h => ⟨congrFun h ⟨true, Finset.mem_univ _⟩, congrFun h ⟨false, Finset.mem_univ _⟩⟩,
    fun h => by rw [h.1, h.2]⟩

/-- A sum over configurations is a sum over both qubits. -/
theorem sum_conf {M : Type*} [AddCommMonoid M] (f : (∀ _ : (Finset.univ : Finset Bool), Fin 2) → M) :
    ∑ u, f u = ∑ i, ∑ j, f (conf i j) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_bijective (fun p : Fin 2 × Fin 2 => conf p.1 p.2)
    ⟨fun p q h => Prod.ext (conf_inj.1 h).1 (conf_inj.1 h).2,
      fun u => ⟨(_, _), (conf_surjective u).symm⟩⟩ _ _ fun _ => rfl).symm

/-- The matrix of an operator of the site `true` among the two. -/
theorem opMatrix_embed_true (a : VolumeOp (fun _ : Bool => 2) {true}) (i j k l : Fin 2) :
    opMatrix (embed {true} a) (conf i j) (conf k l) =
      if j = l then opMatrix a (fun _ => i) (fun _ => k) else 0 := by
  rw [embed, includeHom_apply, opMatrix_includeOp]
  refine if_congr ⟨fun h => h ⟨false, Finset.mem_univ _⟩ (by simp), fun h x hx => ?_⟩ ?_ rfl
  · obtain ⟨x, _⟩ := x
    cases x
    · exact h
    · simp at hx
  · congr 1 <;> funext ⟨x, hx⟩ <;> obtain rfl := Finset.mem_singleton.1 hx <;> rfl

/-- The matrix of an operator of the site `false` among the two. -/
theorem opMatrix_embed_false (a : VolumeOp (fun _ : Bool => 2) {false}) (i j k l : Fin 2) :
    opMatrix (embed {false} a) (conf i j) (conf k l) =
      if i = k then opMatrix a (fun _ => j) (fun _ => l) else 0 := by
  rw [embed, includeHom_apply, opMatrix_includeOp]
  refine if_congr ⟨fun h => h ⟨true, Finset.mem_univ _⟩ (by simp), fun h x hx => ?_⟩ ?_ rfl
  · obtain ⟨x, _⟩ := x
    cases x
    · simp at hx
    · exact h
  · congr 1 <;> funext ⟨x, hx⟩ <;> obtain rfl := Finset.mem_singleton.1 hx <;> rfl

/-- The two qubits form a quasi-local algebra. -/
theorem isQuasiLocalAlgebra : IsQuasiLocalAlgebra (fun _ : Bool => 2) embed := by
  refine ⟨fun X a b h => ?_, fun {X Λ} h a => ?_, ?_⟩
  · refine opMatrix_injective (Matrix.ext fun u v => ?_)
    let e : (∀ _ : X, Fin 2) → ∀ _ : (Finset.univ : Finset Bool), Fin 2 := fun w x =>
      if hx : x.1 ∈ X then w ⟨x.1, hx⟩ else 0
    have he : ∀ w, (fun i : X => e w ⟨i.1, Finset.mem_univ _⟩) = w := fun w =>
      funext fun i => dif_pos i.2
    have h1 := congrFun (congrFun (congrArg opMatrix h) (e u)) (e v)
    rw [embed, includeHom_apply, includeHom_apply, opMatrix_includeOp, opMatrix_includeOp,
      if_pos fun i hi => by simp [e, hi], if_pos fun i hi => by simp [e, hi], he u, he v] at h1
    exact h1
  · refine opMatrix_injective (Matrix.ext fun u v => ?_)
    simp only [embed, includeHom_apply, opMatrix_includeOp]
    rw [← ite_and]
    refine if_congr ⟨fun hh i hi => ?_, fun hh => ⟨fun i hi => hh i fun hx => hi (h hx),
      fun j hj => hh ⟨j.1, Finset.mem_univ _⟩ hj⟩⟩ rfl rfl
    by_cases hy : (i : Bool) ∈ Λ
    · exact hh.2 ⟨i.1, hy⟩ hi
    · exact hh.1 i hy
  · refine Dense.mono (fun x _ => Set.mem_iUnion.2 ⟨Finset.univ, x, ?_⟩) dense_univ
    refine opMatrix_injective (Matrix.ext fun u v => ?_)
    rw [embed, includeHom_apply, opMatrix_includeOp, if_pos fun i hi => by simp at hi]

/-- The algebra of the site `true` consists of the operators of that site. -/
theorem mem_regionAlgebra_iff {x : Pair} :
    x ∈ isQuasiLocalAlgebra.regionAlgebra {true} ↔ ∃ a, embed {true} a = x := by
  refine ⟨fun hx => ?_, ?_⟩
  · have hC : IsClosed ((embed {true}).range : Set Pair) :=
      (LinearMap.range (embed {true}).toAlgHom.toLinearMap).closed_of_finiteDimensional
    refine isQuasiLocalAlgebra.regionAlgebra_le hC (fun X hX a => ?_) hx
    have hX' : X ⊆ {true} := fun y hy => Finset.mem_singleton.2 (hX hy)
    exact ⟨includeOp hX' a, isQuasiLocalAlgebra.apply_includeOp hX' a⟩
  · rintro ⟨a, rfl⟩
    exact isQuasiLocalAlgebra.apply_mem_regionAlgebra (by simp) a

/-- An operator of both qubits commuting with the site `false` lies on the site `true`. -/
theorem exists_of_commute {x : Pair} (h : ∀ b, Commute x (embed {false} b)) :
    ∃ a, embed {true} a = x := by
  let c : Fin 2 → ∀ _ : ({false} : Finset Bool), Fin 2 := fun i _ => i
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun u v =>
    opMatrix x (conf (u ⟨true, Finset.mem_singleton_self _⟩) 0)
      (conf (v ⟨true, Finset.mem_singleton_self _⟩) 0)), opMatrix_injective (Matrix.ext fun u v => ?_)⟩
  rw [conf_surjective u, conf_surjective v, opMatrix_embed_true]
  generalize u ⟨true, _⟩ = i, u ⟨false, _⟩ = j, v ⟨true, _⟩ = k, v ⟨false, _⟩ = l
  have key : ∀ b, opMatrix x * opMatrix (embed {false} b) = opMatrix (embed {false} b) * opMatrix x :=
    fun b => by
      rw [show opMatrix x * opMatrix (embed {false} b) = opMatrix (x * embed {false} b) from
        (map_mul _ _ _).symm, (h b).eq]
      exact map_mul _ _ _
  have hc : ∀ {p q}, c p = c q → p = q := fun e => congrFun e ⟨false, Finset.mem_singleton_self _⟩
  -- compare the entries at `(i, j)`, `(k, 0)` after multiplying by the matrix unit `(l, 0)`
  have e := congrFun (congrFun (key (matrixUnit (d := fun _ : Bool => 2) {false} (c l) (c 0)))
    (conf i j)) (conf k 0)
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_conf, sum_conf] at e
  simp only [opMatrix_embed_false, opMatrix_matrixUnit, mul_ite, mul_zero, ite_mul, zero_mul,
    Matrix.single_apply, mul_one, one_mul] at e
  have hiff : ∀ p q : Fin 2, ((fun _ => p) = fun _ : ({false} : Finset Bool) => q) ↔ p = q :=
    fun p q => ⟨fun e => hc e, fun e => by rw [e]⟩
  simp [c, hiff] at e
  refine Eq.trans ?_ e.symm
  show (if j = l then (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.toEuclideanCLM (𝕜 := ℂ) _) _ _
    else 0) = _
  rw [StarAlgEquiv.symm_apply_apply]
  exact if_congr eq_comm rfl rfl

/-- The Bell vector. -/
noncomputable def vec : EuclideanSpace ℂ (∀ _ : (Finset.univ : Finset Bool), Fin 2) :=
  WithLp.toLp 2 fun u =>
    if u ⟨true, Finset.mem_univ _⟩ = u ⟨false, Finset.mem_univ _⟩ then ((Real.sqrt 2)⁻¹ : ℂ) else 0

/-- Coordinates of the image of a vector. -/
theorem apply_coord (T : Pair) (v : EuclideanSpace ℂ (∀ _ : (Finset.univ : Finset Bool), Fin 2))
    (u : ∀ _ : (Finset.univ : Finset Bool), Fin 2) : T v u = ∑ w, opMatrix T u w * v w := by
  have h : T = Matrix.toEuclideanCLM (𝕜 := ℂ) (opMatrix T) :=
    (StarAlgEquiv.apply_symm_apply _ _).symm
  conv_lhs => rw [h]
  rfl

/-- The functional of the Bell vector. -/
noncomputable def state : Pair →ₗ[ℂ] ℂ where
  toFun a := ⟪vec, a vec⟫_ℂ
  map_add' a b := by rw [add_apply, inner_add_right]
  map_smul' r a := by rw [smul_apply, inner_smul_right]; rfl

/-- The Bell vector is cyclic for the site `true`. -/
theorem cyclic (v : EuclideanSpace ℂ (∀ _ : (Finset.univ : Finset Bool), Fin 2)) :
    ∃ a, embed {true} a vec = v := by
  refine ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun u w => (Real.sqrt 2 : ℂ) *
    v (conf (u ⟨true, Finset.mem_singleton_self _⟩) (w ⟨true, Finset.mem_singleton_self _⟩))), ?_⟩
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
  ext u
  rw [conf_surjective u, apply_coord, sum_conf]
  generalize u ⟨true, _⟩ = i, u ⟨false, _⟩ = j
  simp only [opMatrix_embed_true, vec]
  rw [Finset.sum_eq_single j (fun m _ hm => ?_) (by simp),
    Finset.sum_eq_single j (fun m _ hm => by simp [Ne.symm hm]) (by simp)]
  · rw [if_pos rfl]
    show (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (Matrix.toEuclideanCLM (𝕜 := ℂ) _) _ _ * _ = _
    rw [StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
    show _ * (if j = j then ((Real.sqrt 2)⁻¹ : ℂ) else 0) = _
    rw [if_pos rfl, mul_right_comm, mul_inv_cancel₀ h2, one_mul]
  · refine Finset.sum_eq_zero fun l _ => ?_
    show _ * (if m = l then ((Real.sqrt 2)⁻¹ : ℂ) else 0) = 0
    split_ifs with h3 h4
    · exact absurd (h4.trans h3.symm) hm
    all_goals simp

/-- The Pauli matrix of `g`: clock and shift of order two. -/
noncomputable def pauliMatrix (g : Multiplicative (ZMod 2 × ZMod 2)) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Representation.clockShiftMatrix 2 g, Representation.clockShiftMatrix_mem 2 g⟩

/-- The Pauli matrices are real. -/
theorem star_pauliMatrix_apply (g : Multiplicative (ZMod 2 × ZMod 2)) (k l : Fin 2) :
    star ((pauliMatrix g : Matrix (Fin 2) (Fin 2) ℂ) k l) =
      (pauliMatrix g : Matrix (Fin 2) (Fin 2) ℂ) k l := by
  suffices ∀ i j : ZMod 2, star (Representation.clockShiftMatrix 2 g i j) =
      Representation.clockShiftMatrix 2 g i j from this k l
  intro i j
  simp only [Representation.clockShiftMatrix, Matrix.of_apply]
  split_ifs
  · have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    rw [RCLike.star_def, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
      neg_eq_of_add_eq_zero_left (h2 _)]
  · simp

/-- The Pauli matrix of `g` at every site of a set of the two. -/
noncomputable def pauli (X : Finset Bool) (g : Multiplicative (ZMod 2 × ZMod 2)) :
    unitary (VolumeOp (fun _ : Bool => 2) X) :=
  ⟨productOp fun _ : X => (pauliMatrix g : Matrix (Fin 2) (Fin 2) ℂ), by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> rw [star_productOp, productOp_mul] <;>
      refine Eq.trans (congrArg productOp (funext fun _ => ?_)) productOp_one
    · exact (Unitary.mem_iff.1 (pauliMatrix g).2).1
    · exact (Unitary.mem_iff.1 (pauliMatrix g).2).2⟩

/-- Conjugation by the Pauli matrix of `g` at both sites. -/
noncomputable def flip (g : Multiplicative (ZMod 2 × ZMod 2)) : Pair ≃⋆ₐ[ℂ] Pair :=
  Unitary.conjStarAlgAut ℂ Pair (pauli Finset.univ g)

/-- On one site the symmetry is conjugation by its Pauli matrix. -/
theorem flip_embed (g : Multiplicative (ZMod 2 × ZMod 2)) (a : VolumeOp (fun _ : Bool => 2) {true}) :
    flip g (embed {true} a) = embed {true} ((pauli {true} g : VolumeOp (fun _ : Bool => 2) {true}) *
      a * star (pauli {true} g : VolumeOp (fun _ : Bool => 2) {true})) := by
  rw [flip, Unitary.conjStarAlgAut_apply, embed, includeHom_apply, includeHom_apply]
  exact productOp_conj_includeOp (Finset.subset_univ _) (fun _ => pauliMatrix g) a

/-- The two Pauli matrices fix the Bell vector. -/
theorem pauli_vec (g : Multiplicative (ZMod 2 × ZMod 2)) :
    (pauli Finset.univ g : Pair) vec = vec := by
  ext u
  rw [conf_surjective u, apply_coord, sum_conf]
  generalize u ⟨true, _⟩ = i, u ⟨false, _⟩ = j
  set P := (pauliMatrix g : Matrix (Fin 2) (Fin 2) ℂ) with hPdef
  have hP : ∀ k l, opMatrix (pauli Finset.univ g : Pair) (conf i j) (conf k l) = P i k * P j l :=
    fun k l => by
    rw [pauli, opMatrix_productOp, show (Finset.univ : Finset (Finset.univ : Finset Bool)) =
      {⟨true, Finset.mem_univ _⟩, ⟨false, Finset.mem_univ _⟩} from by decide,
      Finset.prod_pair (by decide)]
    rfl
  have h1 := congrFun (congrFun (Unitary.mem_iff.1 (pauliMatrix g).2).2 i) j
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
  have hs : ∀ k l, star (P k l) = P k l := star_pauliMatrix_apply g
  simp only [Matrix.star_apply, ← hPdef, hs, Matrix.one_apply] at h1
  simp only [hP, vec, Fin.sum_univ_two]
  simp only [conf, Bool.false_eq_true, if_false, if_true]
  fin_cases i <;> fin_cases j <;> simp at h1 ⊢ <;> linear_combination ((Real.sqrt 2)⁻¹ : ℂ) * h1

/-- The Bell state is invariant. -/
theorem apply_flip (g : Multiplicative (ZMod 2 × ZMod 2)) (a : Pair) :
    state (flip g a) = state a := by
  set P : Pair := (pauli Finset.univ g : Pair) with hP
  have hv : star P vec = vec := by
    conv_lhs => rw [← pauli_vec g, ← hP]
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      Unitary.star_mul_self_of_mem (pauli Finset.univ g).2, one_apply_eq_self]
  show ⟪vec, flip g a vec⟫_ℂ = ⟪vec, a vec⟫_ℂ
  rw [flip, Unitary.conjStarAlgAut_apply, ← hP, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, hv, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hv]

/-- The Pauli matrices of a set of the two sites multiply up to one phase for each site. -/
theorem pauli_mul (X : Finset Bool) (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    (pauli X g : VolumeOp (fun _ : Bool => 2) X) * pauli X h =
      (Representation.clockShiftPhase 2 g h : ℂ) ^ X.card •
        (pauli X (g * h) : VolumeOp (fun _ : Bool => 2) X) := by
  simp only [pauli, productOp_mul]
  have hm : (pauliMatrix g : Matrix (Fin 2) (Fin 2) ℂ) * (pauliMatrix h : Matrix (Fin 2) (Fin 2) ℂ) =
      (Representation.clockShiftPhase 2 g h : ℂ) • (pauliMatrix (g * h) : Matrix (Fin 2) (Fin 2) ℂ) :=
    Representation.clockShiftMatrix_mul 2 g h
  rw [hm, productOp, productOp, ← map_smul]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  simp [Finset.prod_mul_distrib]

/-- The phases of two sites cancel. -/
theorem phase_sq (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    (Representation.clockShiftPhase 2 g h : ℂ) ^ 2 = 1 := by
  have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [sq, ← Circle.coe_mul, Representation.clockShiftPhase, ← AddChar.map_add_eq_mul, h2,
    AddChar.map_zero_eq_one, Circle.coe_one]

/-- Both sites together carry the Pauli matrices as a representation. -/
theorem pauli_univ_mul (g h : Multiplicative (ZMod 2 × ZMod 2)) :
    (pauli Finset.univ g : Pair) * pauli Finset.univ h = (pauli Finset.univ (g * h) : Pair) := by
  refine (pauli_mul Finset.univ g h).trans ?_
  have hc : (Finset.univ : Finset Bool).card = 2 := rfl
  rw [hc, phase_sq]
  exact one_smul _ _

/-- The symmetry maps the algebra of the site `true` onto itself. -/
theorem flip_image (g : Multiplicative (ZMod 2 × ZMod 2)) :
    flip g '' (isQuasiLocalAlgebra.regionAlgebra {true} : Set Pair) =
      (isQuasiLocalAlgebra.regionAlgebra {true} : Set Pair) := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := mem_regionAlgebra_iff.1 hx
    exact mem_regionAlgebra_iff.2 ⟨_, (flip_embed g a).symm⟩
  · obtain ⟨a, rfl⟩ := mem_regionAlgebra_iff.1 hx
    refine ⟨_, mem_regionAlgebra_iff.2 ⟨star (pauli {true} g : VolumeOp (fun _ : Bool => 2) {true}) *
      a * (pauli {true} g : VolumeOp (fun _ : Bool => 2) {true}), rfl⟩, ?_⟩
    rw [flip_embed, ← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem (pauli {true} g).2,
      one_mul, mul_assoc, Unitary.mul_star_self_of_mem (pauli {true} g).2, mul_one]

end Quantum.Lattice.BellPair
