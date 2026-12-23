/-
The dimension of the ground space of graded vector spaces on a lattice with boundary.
-/
import Canon.Lemmas.Checks.StringNetPlaquette
import Canon.Lemmas.StringNet.GappedBoundary.GroundSpace
import Canon.Lemmas.StringNet.GappedBoundary.VacuumCoefficient
import Canon.Lemmas.StringNet.GappedBoundary.VecGModel
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Trace

/-!
# The number of ground states

For `Vec_G^ω` with the regular boundary the loops in the plaquettes act on the matched states as a
power of `G`, and shift the labels of the boundary edges freely. If every plaquette has a boundary
edge, the dimension of the ground space is thus the number of matched labellings divided by a power
of the order of `G`. On a disc cut by one edge it is one. On an annulus cut by one edge, which has
the only plaquette on both of its sides, it is the order of `G`.

* `StringNet.GappedBoundary.trace_siteMap`: the trace of an operator made of site operators.
* `StringNet.GappedBoundary.card_pow_mul_finrank_ker_hamiltonian`: the number of ground states.
* `StringNet.GappedBoundary.finrank_ker_hamiltonian_disc`,
  `StringNet.GappedBoundary.finrank_ker_hamiltonian_annulus`: the two examples.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet.GappedBoundary

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG SurfaceLattice
open scoped TensorProduct

section Trace

variable {k : Type*} [Field k]

/-- The trace of a tensor product of endomorphisms is the product of their traces. -/
theorem trace_piTensorProduct_map {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] [∀ i, Module.Finite k (A i)]
    (f : ∀ i, Module.End k (A i)) :
    LinearMap.trace k (⨂[k] i, A i) (PiTensorProduct.map f) =
      ∏ i, LinearMap.trace k (A i) (f i) := by
  classical
  let b := fun i => Module.finBasis k (A i)
  rw [LinearMap.trace_eq_matrix_trace k (Basis.piTensorProduct b), Matrix.trace]
  simp only [LinearMap.trace_eq_matrix_trace k (b _), Matrix.trace, Matrix.diag_apply,
    LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply]
  exact (Fintype.prod_sum fun i j => (b i).repr (f i (b i j)) j).symm

/-- The dimension of the vectors that a finite group fixes is the average of its traces. -/
theorem card_mul_finrank_fixed [CharZero k] {Γ : Type*} [Group Γ] [Fintype Γ] {A : Type*}
    [AddCommGroup A] [Module k A] [Module.Finite k A] {T : Γ → Module.End k A}
    (hT : ∀ s t, T s * T t = T (s * t)) {p : Submodule k A} (hp : ∀ a, a ∈ p ↔ ∀ s, T s a = a) :
    (Fintype.card Γ : k) * Module.finrank k p = ∑ s, LinearMap.trace k A (T s) := by
  have h0 : (Fintype.card Γ : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h : LinearMap.IsProj p ((Fintype.card Γ : k)⁻¹ • ∑ s, T s) := by
    refine ⟨fun a => (hp _).2 fun t => ?_, fun a ha => ?_⟩
    · rw [LinearMap.smul_apply, map_smul, ← Module.End.mul_apply, Finset.mul_sum]
      simp only [hT]
      rw [(Group.mulLeft_bijective t).sum_comp T]
    · simp [(hp a).1 ha, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  rw [← h.trace, map_smul, map_sum, smul_eq_mul, mul_inv_cancel_left₀ h0]

/-- The trace of keeping one component is its dimension. -/
theorem trace_single_comp_proj {I : Type*} [Finite I] [DecidableEq I] {A : I → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] [∀ i, Module.Finite k (A i)] (i : I) :
    LinearMap.trace k (∀ j, A j) (LinearMap.single k A i ∘ₗ LinearMap.proj i) =
      Module.finrank k (A i) := by
  rw [LinearMap.trace_comp_comm', LinearMap.proj_comp_single_same, LinearMap.trace_id]

open Classical in
/-- The trace of a change of a label. -/
theorem trace_relabel {I : Type*} [Finite I] (y y' : I) :
    LinearMap.trace k (I → k) (relabel k y y') = if y = y' then 1 else 0 := by
  rw [relabel, LinearMap.trace_comp_comm']
  split_ifs with h
  · subst h
    rw [LinearMap.proj_comp_single_same, LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  · rw [LinearMap.proj_comp_single_ne k _ _ _ h, map_zero]

end Trace

section Site

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [IsModuleCategory k C M] [Finite (SimpleClass C)]
  [Finite (SimpleClass M)] {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]
  (L : SurfaceLattice V W E)

/-- The trace of an operator made of site operators is the product of their traces. -/
theorem trace_siteMap (fE : E → Module.End k (SimpleClass C → k))
    (fW : W → Module.End k (SimpleClass M → k)) (fV : ∀ v, Module.End k (L.BulkSite k C v))
    (fB : ∀ w, Module.End k (L.BoundarySite k C M w)) :
    LinearMap.trace k (L.Space k C M) (L.siteMap k C M fE fW fV fB) =
      (∏ e, LinearMap.trace k _ (fE e)) * (∏ w, LinearMap.trace k _ (fW w)) *
        ((∏ v, LinearMap.trace k _ (fV v)) * ∏ w, LinearMap.trace k _ (fB w)) := by
  refine (LinearMap.trace_tensorProduct' (R := k)
    (M := (⨂[k] _ : E, (SimpleClass C → k)) ⊗[k] (⨂[k] _ : W, (SimpleClass M → k)))
    (N := (⨂[k] v, L.BulkSite k C v) ⊗[k] (⨂[k] w, L.BoundarySite k C M w)) _ _).trans ?_
  simp only [LinearMap.trace_tensorProduct', trace_piTensorProduct_map]

omit [Fintype V] [Fintype W] [Fintype E] in
/-- The space of the model is finite-dimensional. -/
theorem finite_space : Module.Finite k (L.Space k C M) :=
  have := L.finite_vertex
  have := L.finite_boundaryVertex
  have := L.finite_edge
  inferInstanceAs (Module.Finite k (((⨂[k] _ : E, (SimpleClass C → k)) ⊗[k]
    (⨂[k] _ : W, (SimpleClass M → k))) ⊗[k] ((⨂[k] v, L.BulkSite k C v) ⊗[k]
      (⨂[k] w, L.BoundarySite k C M w))))

end Site

attribute [local instance] MonoidalCategory.selfLeftAction
attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor
  IsFusion.toIsMultifusion

variable {G : Type} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G ℂˣ)
  {V W E : Type*} (L : SurfaceLattice V W E)

/-- The labellings of the edges by degrees that multiply at every vertex. -/
def matchedDegrees : Set ((E → G) × (W → G)) :=
  {l | (∀ v, l.1 (L.leg v 0) = l.1 (L.leg v 1) * l.1 (L.leg v 2)) ∧
    ∀ w, if L.boundarySplit w then l.2 (L.next.symm w) = l.1 (L.boundaryLeg w) * l.2 w
      else l.2 w = l.1 (L.boundaryLeg w) * l.2 (L.next.symm w)}

omit [Finite G] in
/-- The simple objects multiply as their degrees. -/
theorem nonempty_out_tensor_out_iso (x y : G) :
    Nonempty ((simpleClassEquiv ℂ ω x).out ⊗ (simpleClassEquiv ℂ ω y).out ≅
      (simpleClassEquiv ℂ ω (x * y)).out) := by
  obtain ⟨ex⟩ := nonempty_out_simpleClassEquiv_iso ℂ ω x
  obtain ⟨ey⟩ := nonempty_out_simpleClassEquiv_iso ℂ ω y
  obtain ⟨exy⟩ := nonempty_out_simpleClassEquiv_iso ℂ ω (x * y)
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ) (ω := ω) x y
  exact ⟨(ex ⊗ᵢ ey) ≪≫ e ≪≫ exy.symm⟩

omit [Finite G] in
/-- The simple object of degree one is the unit. -/
theorem nonempty_out_one_iso : Nonempty ((simpleClassEquiv ℂ ω 1).out ≅ 𝟙_ (VecG ℂ ω)) := by
  obtain ⟨e⟩ := nonempty_out_simpleClassEquiv_iso ℂ ω 1
  obtain ⟨u⟩ := nonempty_unit_iso_single (k := ℂ) (ω := ω)
  exact ⟨e ≪≫ u.symm⟩

section Loops

variable [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
  [Fintype (SimpleClass (VecG ℂ ω))]

/-- Loops of the degrees `s p` in all plaquettes `p`. -/
abbrev degreeLoops (s : L.Plaquette → G) : Module.End ℂ (L.Space ℂ (VecG ℂ ω) (VecG ℂ ω)) :=
  L.colourOperator ℂ (VecG ℂ ω) (VecG ℂ ω) (fun p => (simpleClassEquiv ℂ ω (s p)).out)
    (fun _ => True) fun _ => True

omit [Finite G] [Fintype W] [Fintype E] [DecidableEq W] [DecidableEq E]
  [Fintype (SimpleClass (VecG ℂ ω))] in
/-- There is no vertex outside all vertices. -/
theorem trivialOutside_true (s : L.Plaquette → VecG ℂ ω) :
    L.TrivialOutside (fun _ => True) (fun _ => True) s := by
  rintro p (⟨v, hv, -⟩ | ⟨w, hw, -⟩)
  exacts [absurd trivial hv, absurd trivial hw]

/-- Loops in all plaquettes multiply as their degrees. -/
theorem degreeLoops_mul (s t : L.Plaquette → G) :
    degreeLoops ω L s * degreeLoops ω L t = degreeLoops ω L (s * t) :=
  colourOperator_mul (trivialOutside_true ω L _) (trivialOutside_true ω L _)
    (trivialOutside_true ω L _) fun p => nonempty_out_tensor_out_iso ω (s p) (t p)

/-- Loops of degree one keep the matched states. -/
theorem degreeLoops_one :
    degreeLoops ω L 1 =
      L.matchOperator ℂ (VecG ℂ ω) (VecG ℂ ω) (fun _ => True) fun _ => True := by
  rw [← colourOperator_one]
  exact colourOperator_congr (trivialOutside_true ω L _) (trivialOutside_true ω L _) fun _ =>
    nonempty_out_one_iso ω

variable [Fintype V]

/-- Loops that shift the label of a boundary edge have trace zero. -/
theorem trace_degreeLoops_eq_zero {s : L.Plaquette → G} {w : W} (hw : s (L.sidePlaquette w) ≠ 1) :
    LinearMap.trace ℂ _ (degreeLoops ω L s) = 0 := by
  classical
  let σ := simpleClassEquiv ℂ ω
  rw [degreeLoops, colourOperator, map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  have e : ∀ w, Nonempty ((σ (s (L.sidePlaquette w))).out ⊗ (l.2 w).out ≅
      (σ (s (L.sidePlaquette w) * σ.symm (l.2 w))).out) := fun w => by
    simpa only [σ, Equiv.apply_symm_apply] using
      nonempty_out_tensor_out_iso ω (s (L.sidePlaquette w)) (σ.symm (l.2 w))
  have key := (sumTerm_eq_resolved (fun _ => True) (fun _ => True)
    ((L.colourFamily ℂ (VecG ℂ ω) (VecG ℂ ω) fun p => (σ (s p)).out).at l)
    (fun e => someResolution ℂ _)
    (fun w => outResolution (σ (s (L.sidePlaquette w) * σ.symm (l.2 w))))
    (fun _ => 𝟙 _) (fun _ => 𝟙 _) (fun w => (e w).some.inv) fun w => (e w).some.hom).trans
    (congrArg₂ (resolved _ _ _) (funext fun _ => Category.comp_id _)
      (funext fun w => (e w).some.hom_inv_id))
  refine (congrArg (LinearMap.trace ℂ _) key.symm).trans ?_
  unfold sumTerm
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [insertionTerm, trace_siteMap]
  refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ w) ?_)) _
  rw [trace_relabel, if_neg]
  intro h
  refine hw (mul_eq_right.1 (σ.injective (h.symm.trans (σ.apply_symm_apply _).symm)))

omit [DecidableEq W] [DecidableEq E] [Fintype (SimpleClass (VecG ℂ ω))] in
open Classical in
/-- Keeping one labelling has trace one when the degrees multiply and zero otherwise. -/
theorem trace_matchTerm (l : (E → G) × (W → G)) :
    LinearMap.trace ℂ _ (L.matchTerm ℂ (VecG ℂ ω) (VecG ℂ ω) (fun _ => True) (fun _ => True)
      (fun e => simpleClassEquiv ℂ ω (l.1 e), fun w => simpleClassEquiv ℂ ω (l.2 w))) =
      if l ∈ matchedDegrees L then 1 else 0 := by
  have hV : ∀ v, LinearMap.trace ℂ (L.BulkSite ℂ (VecG ℂ ω) v)
      (LinearMap.single ℂ _ (fun i => simpleClassEquiv ℂ ω (l.1 (L.leg v i))) ∘ₗ
        LinearMap.proj fun i => simpleClassEquiv ℂ ω (l.1 (L.leg v i))) =
      if l.1 (L.leg v 0) = l.1 (L.leg v 1) * l.1 (L.leg v 2) then 1 else 0 := fun v => by
    rw [trace_single_comp_proj, finrank_bulkSpin_vecG]
    simp
  have hB : ∀ w, LinearMap.trace ℂ (L.BoundarySite ℂ (VecG ℂ ω) (VecG ℂ ω) w)
      (LinearMap.single ℂ _ (simpleClassEquiv ℂ ω (l.1 (L.boundaryLeg w)),
          simpleClassEquiv ℂ ω (l.2 (L.next.symm w)), simpleClassEquiv ℂ ω (l.2 w)) ∘ₗ
        LinearMap.proj (simpleClassEquiv ℂ ω (l.1 (L.boundaryLeg w)),
          simpleClassEquiv ℂ ω (l.2 (L.next.symm w)), simpleClassEquiv ℂ ω (l.2 w))) =
      if (if L.boundarySplit w then l.2 (L.next.symm w) = l.1 (L.boundaryLeg w) * l.2 w
        else l.2 w = l.1 (L.boundaryLeg w) * l.2 (L.next.symm w)) then 1 else 0 := fun w => by
    rw [trace_single_comp_proj, finrank_boundarySpin_vecG]
    simp
  rw [matchTerm, trace_siteMap]
  simp only [trace_relabel, if_true, Finset.prod_const_one, hV, hB, Finset.prod_boole,
    Finset.mem_univ, true_imp_iff, ite_zero_mul_ite_zero, mul_one, one_mul]
  exact if_congr Iff.rfl rfl rfl

/-- The trace of keeping the matched states is the number of matched labellings. -/
theorem trace_matchOperator :
    LinearMap.trace ℂ _ (L.matchOperator ℂ (VecG ℂ ω) (VecG ℂ ω) (fun _ => True) fun _ => True) =
      Nat.card (matchedDegrees (G := G) L) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let σ := simpleClassEquiv ℂ ω
  rw [matchOperator, map_sum, ← (((Equiv.refl E).arrowCongr σ).prodCongr
    ((Equiv.refl W).arrowCongr σ)).sum_comp, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Finset.sum_boole]
  exact Finset.sum_congr rfl fun l _ => trace_matchTerm ω L l

omit [Fintype V] in
/-- The ground states are the states that the loops of all degrees fix. -/
theorem mem_ker_hamiltonian_iff_degreeLoops [Nonempty W]
    (φ : L.Space ℂ (VecG ℂ ω) (VecG ℂ ω)) :
    φ ∈ LinearMap.ker (L.hamiltonian ℂ (VecG ℂ ω) (VecG ℂ ω)) ↔
      ∀ s, degreeLoops ω L s φ = φ := by
  classical
  let σ := simpleClassEquiv ℂ ω
  let T := fun p x => L.plaquetteLoop ℂ (VecG ℂ ω) (VecG ℂ ω) p (σ x).out
  have hT : ∀ p x, T p x * degreeLoops ω L 1 = degreeLoops ω L (Pi.mulSingle p x) := fun p x => by
    simp only [T]
    rw [degreeLoops_one, plaquetteLoop_eq_onePlaquette, colourOperator_mul_matchOperator
      (L.trivialOutside_onePlaquette p _ (fun _ => id) fun _ => id)]
    simp only [or_true]
    refine colourOperator_congr (trivialOutside_true ω L _) (trivialOutside_true ω L _) fun q => ?_
    by_cases h : q = p
    · subst h
      simp only [onePlaquette, if_true, Pi.mulSingle_eq_same]
      exact ⟨Iso.refl _⟩
    · simp only [onePlaquette, if_neg h, Pi.mulSingle_eq_of_ne h]
      exact (nonempty_out_one_iso ω).map Iso.symm
  rw [mem_ker_hamiltonian_iff, Checks.forall_term_apply_eq_iff]
  refine ⟨fun h s => ?_, fun h p => ?_⟩
  · have hφ : ∀ p x, T p x φ = φ := fun p x => by
      conv_lhs => rw [← h p, ← Module.End.mul_apply, Checks.plaquetteLoop_mul_plaquetteTerm,
        scalarDim_out, one_smul, h p]
    have hφ₁ : ∀ p, L.matchOperator ℂ (VecG ℂ ω) (VecG ℂ ω) (L.OnPlaquette p)
        (L.BoundaryOnPlaquette p) φ = φ := fun p => by
      rw [← plaquetteLoop_eq_matchOperator L p (nonempty_out_one_iso ω).some]
      exact hφ p 1
    have hS : ∀ S : Finset L.Plaquette, S.Nonempty → L.matchOperator ℂ (VecG ℂ ω) (VecG ℂ ω)
        (fun v => ∃ p ∈ S, L.OnPlaquette p v) (fun w => ∃ p ∈ S, L.BoundaryOnPlaquette p w) φ =
          φ := fun S hS => by
      induction hS using Finset.Nonempty.cons_induction with
      | singleton p => simpa only [Finset.mem_singleton, exists_eq_left] using hφ₁ p
      | cons p S hp hS ih =>
        have h2 := colourOperator_mul_matchOperator (k := ℂ) (M := VecG ℂ ω)
          (act' := fun v => ∃ p ∈ S, L.OnPlaquette p v)
          (actB' := fun w => ∃ p ∈ S, L.BoundaryOnPlaquette p w)
          (L.trivialOutside_one (C := VecG ℂ ω) (act := L.OnPlaquette p)
            (actB := L.BoundaryOnPlaquette p))
        rw [colourOperator_one, colourOperator_one] at h2
        simp only [Finset.mem_cons, exists_eq_or_imp]
        rw [← h2, Module.End.mul_apply, ih, hφ₁]
    have hM : degreeLoops ω L 1 φ = φ := by
      let _ : Fintype L.Plaquette := Fintype.ofFinite _
      have h3 := hS Finset.univ ⟨L.plaquetteAt (.inr (Classical.arbitrary W)), Finset.mem_univ _⟩
      rw [degreeLoops_one]
      convert h3 using 2
      exact congrArg₂ _ (funext fun v => (eq_true ⟨_, Finset.mem_univ _, 0, rfl⟩).symm)
        (funext fun w => (eq_true ⟨_, Finset.mem_univ _, true, rfl⟩).symm)
    let S : Submonoid (L.Plaquette → G) :=
      { carrier := {s | degreeLoops ω L s φ = φ}
        mul_mem' := fun {s t} hs ht => by
          change degreeLoops ω L _ φ = φ
          rw [← degreeLoops_mul, Module.End.mul_apply, ht, hs]
        one_mem' := hM }
    exact Submonoid.pi_mem_of_mulSingle_mem (H := S) s fun p => by
      change degreeLoops ω L _ φ = φ
      rw [← hT, Module.End.mul_apply, hM, hφ]
  · have hp : ∀ i : SimpleClass (VecG ℂ ω), PivotalCategoryB.scalarDim ℂ i.out = 1 ∧
        L.plaquetteLoop ℂ (VecG ℂ ω) (VecG ℂ ω) p i.out φ = φ := fun i => by
      obtain ⟨x, rfl⟩ := σ.surjective i
      refine ⟨scalarDim_out x, ?_⟩
      conv_lhs => rw [← h 1, ← Module.End.mul_apply, hT, h]
    have : Nonempty (SimpleClass (VecG ℂ ω)) := ⟨σ 1⟩
    simp [plaquetteTerm, finsum_eq_sum_of_fintype, hp, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

end Loops

/-- **The number of ground states.** If every plaquette has a boundary edge, the number of ground
states times a power of the order of `G` is the number of matched labellings. -/
theorem card_pow_mul_finrank_ker_hamiltonian [Nonempty W]
    (h : ∀ p : L.Plaquette, ∃ w, L.sidePlaquette w = p) :
    Nat.card G ^ Nat.card L.Plaquette *
        Module.finrank ℂ (LinearMap.ker (L.hamiltonian ℂ (VecG ℂ ω) (VecG ℂ ω))) =
      Nat.card (matchedDegrees (G := G) L) := by
  classical
  have := L.finite_vertex
  have := L.finite_boundaryVertex
  have := L.finite_edge
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (SimpleClass (VecG ℂ ω)) := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite _
  let _ : Fintype W := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite _
  let _ : Fintype L.Plaquette := Fintype.ofFinite _
  have := finite_space (k := ℂ) (C := VecG ℂ ω) (M := VecG ℂ ω) L
  have key := card_mul_finrank_fixed (degreeLoops_mul ω L)
    (mem_ker_hamiltonian_iff_degreeLoops ω L)
  rw [Finset.sum_eq_single 1, degreeLoops_one, trace_matchOperator] at key
  · rw [← Nat.card_eq_fintype_card, Nat.card_fun] at key
    exact_mod_cast key
  · intro s _ hs
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hs
    obtain ⟨w, rfl⟩ := h p
    exact trace_degreeLoops_eq_zero ω L hp
  · exact fun hn => absurd (Finset.mem_univ _) hn

section Cut

variable {W : Type*}

/-- With one bulk edge, which ends at the boundary, every plaquette has a boundary edge. -/
theorem exists_sidePlaquette_eq [Nonempty W] (L : SurfaceLattice Empty W Unit) (p : L.Plaquette) :
    ∃ w, L.sidePlaquette w = p := by
  obtain ⟨⟨e, b⟩ | w, rfl⟩ := Quot.exists_rep p
  · cases b
    · exact ⟨_, (L.rightPlaquette_boundaryLeg (Classical.arbitrary W)).symm⟩
    · exact ⟨_, (L.leftPlaquette_boundaryLeg (Classical.arbitrary W)).symm⟩
  · exact ⟨w, rfl⟩

/-- **One ground state on the disc** cut by one edge. -/
theorem finrank_ker_hamiltonian_disc (L : SurfaceLattice Empty (Fin 2) Unit)
    (hsplit : L.boundarySplit = ![true, false]) (hnext : L.next = Equiv.swap 0 1) :
    Module.finrank ℂ (LinearMap.ker (L.hamiltonian ℂ (VecG ℂ ω) (VecG ℂ ω))) = 1 := by
  have key := card_pow_mul_finrank_ker_hamiltonian ω L (exists_sidePlaquette_eq L)
  have hp : Nat.card L.Plaquette = 2 := by
    let f : L.Plaquette → Fin 2 := Quot.lift
      (Sum.elim (fun s : Unit × Bool => if s.2 then 1 else 0) id) fun s t ⟨c, hc⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hc
        obtain ⟨v, -⟩ | ⟨w, b⟩ := c
        · exact v.elim
        · fin_cases w <;> cases b <;> simp [BoundaryLattice.cornerSidesOf, hsplit, hnext]
    rw [← Nat.card_eq_of_bijective L.sidePlaquette
      ⟨Function.LeftInverse.injective (g := f) fun _ => rfl, exists_sidePlaquette_eq L⟩,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hm : Nat.card (matchedDegrees (G := G) L) = Nat.card G ^ 2 := by
    have h : ∀ l : (Unit → G) × (Fin 2 → G), l ∈ matchedDegrees L ↔ l.2 1 = l.1 () * l.2 0 :=
      fun l => by simp [matchedDegrees, hsplit, hnext, Fin.forall_fin_two]
    rw [sq, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun l => (l.1.1 (), l.1.2 0)
        invFun := fun g => ⟨(fun _ => g.1, ![g.2, g.1 * g.2]), (h _).2 rfl⟩
        left_inv := fun l => Subtype.ext (Prod.ext rfl (funext fun w => by
          fin_cases w
          · rfl
          · exact ((h _).1 l.2).symm))
        right_inv := fun g => rfl }
  rw [hp, hm] at key
  exact Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos 2) (key.trans (mul_one _).symm)

/-- **The ground states on the annulus** cut by one edge are as many as the elements of `G`. -/
theorem finrank_ker_hamiltonian_annulus (L : SurfaceLattice Empty Bool Unit)
    (hsplit : L.boundarySplit = id) (hnext : L.next = Equiv.refl _) :
    Module.finrank ℂ (LinearMap.ker (L.hamiltonian ℂ (VecG ℂ ω) (VecG ℂ ω))) = Nat.card G := by
  have key := card_pow_mul_finrank_ker_hamiltonian ω L (exists_sidePlaquette_eq L)
  have hp : Nat.card L.Plaquette = 1 := by
    have h : ∀ w, L.sidePlaquette w = L.leftPlaquette () := fun w => by
      rw [← Subsingleton.elim (L.boundaryLeg w) (), L.leftPlaquette_boundaryLeg, hnext]
      simp
    refine Nat.card_eq_one_iff_exists.2 ⟨L.leftPlaquette (), fun p => ?_⟩
    obtain ⟨w, rfl⟩ := exists_sidePlaquette_eq L p
    exact h w
  have hm : Nat.card (matchedDegrees (G := G) L) = Nat.card G ^ 2 := by
    have h : ∀ l : (Unit → G) × (Bool → G), l ∈ matchedDegrees L ↔ l.1 () = 1 :=
      fun l => by simp [matchedDegrees, hsplit, hnext, Bool.forall_bool]
    rw [sq, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun l => (l.1.2 false, l.1.2 true)
        invFun := fun g => ⟨(1, fun b => bif b then g.2 else g.1), (h _).2 rfl⟩
        left_inv := fun l => Subtype.ext (Prod.ext (funext fun _ => ((h _).1 l.2).symm)
          (funext fun w => by cases w <;> rfl))
        right_inv := fun g => rfl }
  rw [hp, hm] at key
  exact Nat.eq_of_mul_eq_mul_left (pow_pos Nat.card_pos 1) (key.trans (by ring))

end Cut

end StringNet.GappedBoundary
