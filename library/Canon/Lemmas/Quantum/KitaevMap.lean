import Canon.Lemmas.CombinatorialMap.PureGauge
import Canon.Lemmas.LevinWen.GroundSpace
import Canon.Lemmas.Quantum.GaugeCut
import Canon.Lemmas.Quantum.KitaevModel
import Canon.Quantum.GroundSpace
import Canon.Quantum.KitaevMap

/-!
# The quantum double model on a cell decomposition: ground space

The vertex and face terms of the quantum double model on a combinatorial map are Hermitian
idempotents with a common fixed vector, so the ground space is the space of the common fixed
vectors.  These are the functions of the labellings that are invariant under all gauge
transformations and vanish off the flat labellings.  On the sphere the flat labellings are one
gauge orbit, so the ground space is one-dimensional.

## Main results

* `CombinatorialMapB.gaugeTransform_eq_gauge`: the gauge transformation as an action of functions
  on the vertices.
* `CombinatorialMapB.commute_quantumDoubleVertexTerm`: the vertex terms commute.
* `CombinatorialMapB.mem_groundSpace_quantumDouble_iff_fixed`: on every surface the ground space is
  the space of the common fixed vectors of the terms.
* `CombinatorialMapB.mem_groundSpace_quantumDouble_iff`: the ground space of the sphere.
* `CombinatorialMapB.forall_faceHolonomy_eq_one_iff`: on the sphere, trivial holonomy around all
  faces is being pure gauge.
* `CombinatorialMapB.groundSpace_apply_of_isPureGauge`,
  `CombinatorialMapB.groundSpace_apply_of_not_isPureGauge`: the values of a ground vector.
* `CombinatorialMapB.finrank_groundSpace_quantumDouble`: the ground space of the sphere is
  one-dimensional.
-/

namespace CombinatorialMapB

open Quantum Quantum.GaugeCut

variable {D V E F : Type*} [Finite D] [DecidableEq V] {G : Type*} [Group G]
  (M : CombinatorialMapB D V E F) (o : {dir : E → D // ∀ e, M.edge (dir e) = e})

/-- The gauge transformation at a vertex is the action of the function supported at that vertex
on the graph of the oriented edges. -/
theorem gaugeTransform_eq_gauge (v : V) (g : G) (x : E → G) :
    M.gaugeTransform o v g x =
      GaugeCut.gauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) (Pi.mulSingle v g) x := by
  funext e
  simp only [gaugeTransform, GaugeCut.gauge, Pi.mulSingle_apply]
  split_ifs <;> simp

omit [DecidableEq V] in
/-- Reading the reversed dart inverts the value. -/
theorem dartValue_flip [DecidableEq D] (x : E → G) (d : D) :
    M.dartValue o x (M.flip d) = (M.dartValue o x d)⁻¹ := by
  rcases (M.edge_eq_iff d (o.1 (M.edge d))).1 (o.2 _).symm with h | h
  · simp [dartValue, edge_flip_eq, h, (M.flip_ne d).symm]
  · simp [dartValue, edge_flip_eq, h, M.flip_ne d]

omit [DecidableEq V] in
/-- Reading the oriented dart of an edge gives its label. -/
theorem dartValue_dir [DecidableEq D] (x : E → G) (e : E) :
    M.dartValue o x (o.1 e) = x e := by
  simp [dartValue, o.2 e]

omit [DecidableEq V] in
/-- Trivial holonomy around all faces is flatness of the values read on the darts. -/
theorem forall_faceHolonomy_iff_isFlat [DecidableEq D] (x : E → G) :
    (∀ d, M.faceHolonomy o x d = 1) ↔ M.IsFlat (M.dartValue o x) := by
  refine ⟨fun h => ⟨M.dartValue_flip o x, fun d n hn => ?_⟩, fun h d => ?_⟩
  · have hp := Function.minimalPeriod_pos_of_mem_periodicPts
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d)
    have key := prod_map_range_iterate_eq_one (M.rot⁻¹ * M.flip) (M.dartValue o x) d
      (Function.minimalPeriod (M.rot⁻¹ * M.flip) d) hp Function.iterate_minimalPeriod
      (fun j hj hj0 he => absurd (Function.iterate_injOn_Iio_minimalPeriod
        (f := M.rot⁻¹ * M.flip) (x := d) hj hp he) hj0.ne')
      (by simpa only [faceHolonomy, Equiv.Perm.iterate_eq_pow] using h d) n
      (by rwa [Equiv.Perm.iterate_eq_pow])
    simpa only [Equiv.Perm.iterate_eq_pow] using key
  · exact h.2 d _ (by rw [← Equiv.Perm.iterate_eq_pow]; exact Function.iterate_minimalPeriod)

omit [DecidableEq V] in
/-- On every surface a pure gauge labelling has trivial holonomy around all faces. -/
theorem faceHolonomy_eq_one_of_isPureGauge [DecidableEq D] {x : E → G}
    (hx : IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x) (d : D) :
    M.faceHolonomy o x d = 1 := by
  refine (M.forall_faceHolonomy_iff_isFlat o x).2 ?_ d
  obtain ⟨g, hg⟩ := hx
  have he : M.dartValue o x =
      fun d => ((g⁻¹) (M.vert d))⁻¹ * (g⁻¹) (M.vert (M.flip d)) := by
    funext d
    rcases (M.edge_eq_iff d (o.1 (M.edge d))).1 (o.2 _).symm with h | h
    · rw [← h, dartValue_dir, hg]
      simp
    · have hd : M.flip (o.1 (M.edge d)) = d := by rw [h, M.flip_flip]
      conv_lhs => rw [← hd, dartValue_flip, dartValue_dir, hg]
      simp [h, M.flip_flip]
  rw [he]
  exact isFlat_of_potential M g⁻¹

omit [DecidableEq V] in
/-- On the sphere a labelling has trivial holonomy around all faces exactly when it is pure
gauge. -/
theorem forall_faceHolonomy_eq_one_iff [DecidableEq D] (hM : M.HasGenus 0) (x : E → G) :
    (∀ d, M.faceHolonomy o x d = 1) ↔
      IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x := by
  refine ⟨fun h => ?_, M.faceHolonomy_eq_one_of_isPureGauge o⟩
  obtain ⟨g, hg⟩ := ((M.forall_faceHolonomy_iff_isFlat o x).1 h).exists_potential hM
  exact ⟨g⁻¹, fun e => by simpa [dartValue_dir] using hg (o.1 e)⟩

variable [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]

/-- The value of `A_v ψ` at a labelling is the average of the values of `ψ` at its gauge
transforms at `v`. -/
theorem quantumDoubleVertexTerm_apply (v : V) (ψ : EuclideanSpace ℂ (E → G)) (y : E → G) :
    (M.quantumDoubleVertexTerm o G v ψ).ofLp y = (Fintype.card G : ℂ)⁻¹ *
      ∑ g : G, ψ.ofLp (GaugeCut.gauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e)))
        (Pi.mulSingle v g) y) := by
  simp only [quantumDoubleVertexTerm, smul_apply, sum_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Matrix.of_apply, gaugeTransform_eq_gauge]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  rw [Finset.sum_eq_single (GaugeCut.gauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e)))
    (Pi.mulSingle v g⁻¹) y)]
  · rw [gauge_gauge, ← Pi.mulSingle_mul, mul_inv_cancel, Pi.mulSingle_one,
      show GaugeCut.gauge _ _ (1 : V → G) y = y from funext fun e => by simp [GaugeCut.gauge],
      if_pos rfl, one_mul]
    rfl
  · intro x _ hx
    rw [if_neg, zero_mul]
    rintro rfl
    apply hx
    rw [gauge_gauge, ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one]
    funext e
    simp [GaugeCut.gauge]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- `A_v` is idempotent. -/
theorem quantumDoubleVertexTerm_mul_self (v : V) :
    M.quantumDoubleVertexTerm o G v * M.quantumDoubleVertexTerm o G v =
      M.quantumDoubleVertexTerm o G v := by
  have hc := Quantum.QuantumDouble.card_ne_zero (G := G)
  ext ψ y
  simp only [mul_apply_eq_comp, quantumDoubleVertexTerm_apply, gauge_gauge, ← Pi.mulSingle_mul]
  have hsum : ∀ h : G, ∑ k : G, ψ.ofLp (GaugeCut.gauge (fun e => M.vert (o.1 e))
      (fun e => M.vert (M.flip (o.1 e))) (Pi.mulSingle v (k * h)) y) =
      ∑ m : G, ψ.ofLp (GaugeCut.gauge (fun e => M.vert (o.1 e))
        (fun e => M.vert (M.flip (o.1 e))) (Pi.mulSingle v m) y) :=
    fun h => Fintype.sum_equiv (Equiv.mulRight h) _ _ fun k => rfl
  simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The vertex terms commute. -/
theorem commute_quantumDoubleVertexTerm (v w : V) :
    Commute (M.quantumDoubleVertexTerm o G v) (M.quantumDoubleVertexTerm o G w) := by
  rcases eq_or_ne v w with rfl | hvw
  · exact Commute.refl _
  ext ψ y
  simp only [mul_apply_eq_comp, quantumDoubleVertexTerm_apply, gauge_gauge, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
  rw [(Pi.mulSingle_commute (f := fun _ : V => G) hvw.symm h g).eq]

/-- `A_v` is Hermitian. -/
theorem isSelfAdjoint_quantumDoubleVertexTerm (v : V) :
    IsSelfAdjoint (M.quantumDoubleVertexTerm o G v) := by
  have hm : (Matrix.toEuclideanCLM (𝕜 := ℂ)) ((Fintype.card G : ℂ)⁻¹ • ∑ g : G,
      Matrix.of fun y x : E → G => if y = M.gaugeTransform o v g x then (1 : ℂ) else 0) =
      M.quantumDoubleVertexTerm o G v := by
    simp [quantumDoubleVertexTerm]
  rw [← hm]
  refine IsSelfAdjoint.map ?_ _
  rw [IsSelfAdjoint, star_smul, star_sum, star_inv₀, star_natCast]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
  ext y x
  simp only [Matrix.star_apply, Matrix.of_apply, gaugeTransform_eq_gauge, Equiv.inv_apply]
  have hiff : x = GaugeCut.gauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e)))
        (Pi.mulSingle v g) y ↔
      y = GaugeCut.gauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e)))
        (Pi.mulSingle v g⁻¹) x := by
    constructor <;> rintro rfl <;> rw [gauge_gauge, ← Pi.mulSingle_mul] <;> funext e <;>
      simp [GaugeCut.gauge]
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

/-- `A_v` fixes `ψ` exactly when `ψ` is invariant under the gauge transformations at `v`. -/
theorem quantumDoubleVertexTerm_apply_eq_self_iff (v : V) (ψ : EuclideanSpace ℂ (E → G)) :
    M.quantumDoubleVertexTerm o G v ψ = ψ ↔ ∀ (g : G) (y : E → G),
      ψ.ofLp (GaugeCut.gauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e)))
        (Pi.mulSingle v g) y) = ψ.ofLp y := by
  constructor
  · intro hψ g y
    have key : (M.quantumDoubleVertexTerm o G v ψ).ofLp (GaugeCut.gauge (fun e => M.vert (o.1 e))
        (fun e => M.vert (M.flip (o.1 e))) (Pi.mulSingle v g) y) =
        (M.quantumDoubleVertexTerm o G v ψ).ofLp y := by
      simp only [quantumDoubleVertexTerm_apply, gauge_gauge, ← Pi.mulSingle_mul]
      congr 1
      exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => rfl
    rwa [hψ] at key
  · intro hψ
    have hc := Quantum.QuantumDouble.card_ne_zero (G := G)
    ext y
    rw [quantumDoubleVertexTerm_apply]
    simp only [hψ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

variable [DecidableEq D]

open Classical in
omit [DecidableEq V] in
/-- The value of `B_f ψ` at a labelling. -/
theorem quantumDoubleFaceTerm_apply (f : F) (ψ : EuclideanSpace ℂ (E → G)) (x : E → G) :
    (M.quantumDoubleFaceTerm o G f ψ).ofLp x =
      (if ∀ d, M.face d = f → M.faceHolonomy o x d = 1 then 1 else 0) * ψ.ofLp x := by
  simp [quantumDoubleFaceTerm, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

omit [DecidableEq V] in
/-- `B_f` is idempotent. -/
theorem quantumDoubleFaceTerm_mul_self (f : F) :
    M.quantumDoubleFaceTerm o G f * M.quantumDoubleFaceTerm o G f =
      M.quantumDoubleFaceTerm o G f := by
  ext ψ x
  simp only [mul_apply_eq_comp, quantumDoubleFaceTerm_apply]
  split_ifs <;> simp

omit [DecidableEq V] in
/-- `B_f` is Hermitian. -/
theorem isSelfAdjoint_quantumDoubleFaceTerm (f : F) :
    IsSelfAdjoint (M.quantumDoubleFaceTerm o G f) := by
  refine IsSelfAdjoint.map ?_ _
  rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs <;> simp

omit [DecidableEq V] in
/-- `B_f` fixes `ψ` exactly when `ψ` vanishes at the labellings with a nontrivial holonomy at
`f`. -/
theorem quantumDoubleFaceTerm_apply_eq_self_iff (f : F) (ψ : EuclideanSpace ℂ (E → G)) :
    M.quantumDoubleFaceTerm o G f ψ = ψ ↔
      ∀ x, (∃ d, M.face d = f ∧ M.faceHolonomy o x d ≠ 1) → ψ.ofLp x = 0 := by
  constructor
  · rintro h x ⟨d, hd, hne⟩
    have h1 := M.quantumDoubleFaceTerm_apply o f ψ x
    rw [h, if_neg fun hh => hne (hh d hd), zero_mul] at h1
    exact h1
  · intro h
    ext x
    rw [quantumDoubleFaceTerm_apply]
    by_cases hx : ∀ d, M.face d = f → M.faceHolonomy o x d = 1
    · rw [if_pos hx, one_mul]
    · push Not at hx
      obtain ⟨d, hd, hne⟩ := hx
      rw [h x ⟨d, hd, hne⟩, mul_zero]

variable [Fintype V] [Fintype F]

open Classical in
/-- The ground space of the model on every surface: the vectors that are fixed by all the vertex
terms and all the face terms. -/
theorem mem_groundSpace_quantumDouble_iff_fixed (ψ : EuclideanSpace ℂ (E → G)) :
    ψ ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G) ↔
      (∀ v, M.quantumDoubleVertexTerm o G v ψ = ψ) ∧ ∀ f, M.quantumDoubleFaceTerm o G f ψ = ψ := by
  have hH : M.quantumDoubleHamiltonian o G =
      -∑ i : V ⊕ F, Sum.elim (M.quantumDoubleVertexTerm o G) (M.quantumDoubleFaceTerm o G) i := by
    simp only [quantumDoubleHamiltonian, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      neg_add, sub_eq_add_neg]
  rw [hH, ← SetLike.mem_coe, Quantum.groundSpace_neg_sum_of_norm_two_smul_sub _ ?_ ?_ ?_]
  · simp only [Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  · rintro (v | f) φ
    · exact Quantum.norm_two_smul_apply_sub_of_isSelfAdjoint _
        (M.isSelfAdjoint_quantumDoubleVertexTerm o v) (M.quantumDoubleVertexTerm_mul_self o v) φ
    · exact Quantum.norm_two_smul_apply_sub_of_isSelfAdjoint _
        (M.isSelfAdjoint_quantumDoubleFaceTerm o f) (M.quantumDoubleFaceTerm_mul_self o f) φ
  · rintro (v | f)
    · exact M.isSelfAdjoint_quantumDoubleVertexTerm o v
    · exact M.isSelfAdjoint_quantumDoubleFaceTerm o f
  · refine ⟨WithLp.toLp 2 fun x => if IsPureGauge (fun e => M.vert (o.1 e))
      (fun e => M.vert (M.flip (o.1 e))) x then (1 : ℂ) else 0, fun h => ?_, ?_⟩
    · have h1 := congrArg (fun φ : EuclideanSpace ℂ (E → G) => φ.ofLp 1) h
      simp [show IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e)))
        (1 : E → G) from ⟨1, by simp⟩] at h1
    rintro (v | f)
    · refine (M.quantumDoubleVertexTerm_apply_eq_self_iff o v _).2 fun g x =>
        if_congr ⟨fun hp => ?_, fun hp => hp.gauge _⟩ rfl rfl
      have h' := hp.gauge (Pi.mulSingle v g)⁻¹
      rwa [gauge_gauge, inv_mul_cancel, show GaugeCut.gauge _ _ (1 : V → G) x = x from
        funext fun e => by simp [GaugeCut.gauge]] at h'
    · exact (M.quantumDoubleFaceTerm_apply_eq_self_iff o f _).2 fun x ⟨d, _, hd⟩ =>
        if_neg fun hp => hd (M.faceHolonomy_eq_one_of_isPureGauge o hp d)

/-- The ground space of the model on the sphere: the gauge invariant functions that vanish off
the pure gauge labellings. -/
theorem mem_groundSpace_quantumDouble_iff (hM : M.HasGenus 0)
    (ψ : EuclideanSpace ℂ (E → G)) :
    ψ ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G) ↔
      (∀ g x, ψ.ofLp (GaugeCut.gauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) g x) =
        ψ.ofLp x) ∧
      ∀ x, ¬IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x →
        ψ.ofLp x = 0 := by
  simp only [mem_groundSpace_quantumDouble_iff_fixed, quantumDoubleVertexTerm_apply_eq_self_iff,
    quantumDoubleFaceTerm_apply_eq_self_iff]
  refine and_congr ⟨fun h g x => invariant_gauge _ _ ψ.ofLp h g x,
    fun h v g y => h _ y⟩ ⟨fun h x hx => ?_, fun h f x hx => h x ?_⟩
  · rw [← M.forall_faceHolonomy_eq_one_iff o hM] at hx
    push Not at hx
    obtain ⟨d, hd⟩ := hx
    exact h (M.face d) x ⟨d, rfl, hd⟩
  · obtain ⟨d, -, hd⟩ := hx
    exact fun hp => hd (M.faceHolonomy_eq_one_of_isPureGauge o hp d)

/-- A ground vector takes one value on the pure gauge labellings. -/
theorem groundSpace_apply_of_isPureGauge (hM : M.HasGenus 0) {ψ : EuclideanSpace ℂ (E → G)}
    (hψ : ψ ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G)) {x : E → G}
    (hx : IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x) :
    ψ.ofLp x = ψ.ofLp 1 :=
  apply_eq_of_isPureGauge _ _ ψ.ofLp ((M.mem_groundSpace_quantumDouble_iff o hM ψ).1 hψ).1 hx

/-- A ground vector vanishes off the pure gauge labellings. -/
theorem groundSpace_apply_of_not_isPureGauge (hM : M.HasGenus 0) {ψ : EuclideanSpace ℂ (E → G)}
    (hψ : ψ ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G)) {x : E → G}
    (hx : ¬IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x) :
    ψ.ofLp x = 0 :=
  ((M.mem_groundSpace_quantumDouble_iff o hM ψ).1 hψ).2 x hx

/-- The ground space of the quantum double model on the sphere is one-dimensional. -/
theorem finrank_groundSpace_quantumDouble (hM : M.HasGenus 0) :
    Module.finrank ℂ (Quantum.groundSpace (M.quantumDoubleHamiltonian o G)) = 1 := by
  classical
  let w : EuclideanSpace ℂ (E → G) := WithLp.toLp 2 fun x =>
    if IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x
    then (1 : ℂ) else 0
  have hw : w ∈ Quantum.groundSpace (M.quantumDoubleHamiltonian o G) := by
    refine (M.mem_groundSpace_quantumDouble_iff o hM w).2 ⟨fun g x => ?_, fun x hx => if_neg hx⟩
    refine if_congr ⟨fun hp => ?_, fun hp => hp.gauge g⟩ rfl rfl
    have h' := hp.gauge g⁻¹
    rwa [gauge_gauge, inv_mul_cancel, show GaugeCut.gauge _ _ (1 : V → G) x = x from
      funext fun e => by simp [GaugeCut.gauge]] at h'
  refine finrank_eq_one ⟨w, hw⟩ (fun h => ?_) fun φ => ⟨φ.1.ofLp 1, Subtype.ext ?_⟩
  · have h1 := congrArg (fun φ => (Subtype.val φ : EuclideanSpace ℂ (E → G)).ofLp 1) h
    simp [w, show IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e)))
      (1 : E → G) from ⟨1, by simp⟩] at h1
  · ext x
    by_cases hx : IsPureGauge (fun e => M.vert (o.1 e)) (fun e => M.vert (M.flip (o.1 e))) x
    · simp [w, hx, M.groundSpace_apply_of_isPureGauge o hM φ.2 hx]
    · simp [w, hx, M.groundSpace_apply_of_not_isPureGauge o hM φ.2 hx]

end CombinatorialMapB
