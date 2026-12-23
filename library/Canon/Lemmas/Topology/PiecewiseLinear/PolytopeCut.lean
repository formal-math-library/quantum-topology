/-
Triangulations of polytopes cut out by affine functionals, and PL embeddings made from them.
-/
import Canon.Lemmas.SimplicialComplex.ConvexInFace
import Canon.Lemmas.SimplicialComplex.SignSubdivision
import Canon.Topology.PiecewiseLinear.Spine

/-!
# Polytopes cut out of a complex

* `Geometry.SimplicialComplex.exists_space_eq_inter_halfSpaces`: the part of a finite complex on
  which finitely many affine functionals are nonnegative has a finite triangulation on whose
  simplices further functionals keep one sign.
* `Geometry.SimplicialComplex.exists_space_eq_Icc`: such triangulations of boxes.
* `Geometry.SimplicialComplex.isPLMap_of_eqOn_cells`: a map that is affine on the sign cells of
  finitely many functionals is PL.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem exists_space_eq_inter_halfSpaces (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {P L : Set (E →ᵃ[ℝ] ℝ)} (hP : P.Finite) (hL : L.Finite) :
    ∃ T : SimplicialComplex ℝ E, T.faces.Finite ∧
      T.space = K.space ∩ {x | ∀ ℓ ∈ P, 0 ≤ ℓ x} ∧
      ∀ σ ∈ T.faces, ∀ ℓ ∈ L, (∀ x ∈ convexHull ℝ (σ : Set E), 0 ≤ ℓ x) ∨
        (∀ x ∈ convexHull ℝ (σ : Set E), ℓ x ≤ 0) := by
  classical
  obtain ⟨K', hK', hsp, -, hsign⟩ := exists_subdivision_sign_of_finite K hK (hP.union hL)
  let T : SimplicialComplex ℝ E :=
    { faces := {σ | σ ∈ K'.faces ∧ ∀ v ∈ σ, ∀ ℓ ∈ P, 0 ≤ ℓ v}
      isRelLowerSet_faces := fun σ h => ⟨K'.nonempty_of_mem_faces h.1, fun τ hτ hne =>
        ⟨K'.down_closed h.1 hτ hne, fun v hv => h.2 v (hτ hv)⟩⟩
      indep := fun h => K'.indep h.1
      inter_subset_convexHull := fun hs ht => K'.inter_subset_convexHull hs.1 ht.1 }
  refine ⟨T, hK'.subset fun σ h => h.1, ?_, fun σ hσ ℓ hℓ => hsign σ hσ.1 ℓ (Or.inr hℓ)⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨σ, ⟨hσ, hv⟩, hxσ⟩ := mem_space_iff.1 hx
      exact ⟨hsp ▸ K'.convexHull_subset_space hσ hxσ, fun ℓ hℓ =>
        convexHull_min (fun v hv' => hv v hv' ℓ hℓ) ((convex_Ici (0 : ℝ)).affine_preimage ℓ) hxσ⟩
    · rintro ⟨hx, hxP⟩
      rw [← hsp] at hx
      obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.1 hx
      obtain ⟨w, hw0, hw1, hwx⟩ := (Finset.mem_convexHull' (R := ℝ)).1 hxσ
      refine mem_space_iff.2 ⟨σ.filter fun v => w v ≠ 0, ⟨K'.down_closed hσ
        (Finset.filter_subset _ _) ?_, fun v hv ℓ hℓ => ?_⟩, ?_⟩
      · by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
        rw [Finset.sum_eq_zero fun v hv => not_not.1 (hne hv)] at hw1
        exact zero_ne_one hw1
      · obtain ⟨hvσ, hwv⟩ := Finset.mem_filter.1 hv
        rcases hsign σ hσ ℓ (Or.inl hℓ) with h | h
        · exact h v (subset_convexHull ℝ _ hvσ)
        · have key : ℓ x = ∑ u ∈ σ, w u * ℓ u := by
            rw [← hwx]
            exact affineMap_apply_sum_smul ℓ σ w hw1
          have hnp : ∀ u ∈ σ, w u * ℓ u ≤ 0 := fun u hu =>
            mul_nonpos_of_nonneg_of_nonpos (hw0 u hu) (h u (subset_convexHull ℝ _ hu))
          have h0 : w v * ℓ v = 0 := (Finset.sum_eq_zero_iff_of_nonpos hnp).1
            (le_antisymm (Finset.sum_nonpos hnp) (key ▸ hxP ℓ hℓ)) v hvσ
          exact ((mul_eq_zero.1 h0).resolve_left hwv).ge
      · refine (Finset.mem_convexHull' (R := ℝ)).2 ⟨w, fun v hv => hw0 v
          (Finset.mem_filter.1 hv).1, ?_, ?_⟩
        · rw [Finset.sum_filter_ne_zero, hw1]
        · rw [← hwx]
          exact Finset.sum_filter_of_ne fun v _ h hw => h (by rw [hw, zero_smul])

section Box

variable {n : ℕ}

/-- A simplex of `Fin n → ℝ` around the box `[-R, R]ⁿ`. -/
theorem exists_simplex_superset_box (n : ℕ) (R : ℝ) :
    ∃ K : SimplicialComplex ℝ (Fin n → ℝ), K.faces.Finite ∧
      Icc (fun _ => -|R|) (fun _ => |R|) ⊆ K.space := by
  classical
  set a : ℝ := |R| + 1 with ha
  have ha0 : 0 < a := by positivity
  -- the corners `-a • 1` and `-a • 1 + (2 n + 1) a • e_i`
  let v : Option (Fin n) → Fin n → ℝ := fun o =>
    o.elim (fun _ => -a) fun i => (fun _ => -a) + Pi.single i ((2 * n + 1) * a)
  have hc : (0 : ℝ) < (2 * n + 1) * a := by positivity
  have hv : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ v none]
    let e : {x : Option (Fin n) // x ≠ none} ≃ Fin n :=
      { toFun := fun x => x.1.get (Option.isSome_iff_ne_none.2 x.2)
        invFun := fun i => ⟨some i, Option.some_ne_none i⟩
        left_inv := fun ⟨x, hx⟩ => by ext1; simp
        right_inv := fun i => rfl }
    refine (linearIndependent_equiv' e ?_).2 (((Pi.basisFun ℝ (Fin n)).isUnitSMul (w := fun _ =>
      (2 * n + 1) * a) fun _ => hc.ne'.isUnit).linearIndependent)
    funext x
    obtain ⟨_ | i, hx⟩ := x
    · exact absurd rfl hx
    · simp only [e, v, Module.Basis.isUnitSMul_apply, Pi.basisFun_apply, Function.comp_apply,
        Option.elim, vsub_eq_sub, add_sub_cancel_left]
      exact ((Pi.single_smul' i _ _).symm).trans (by simp)
  let s : Finset (Fin n → ℝ) := Finset.univ.image v
  have hs : AffineIndependent ℝ (fun x => x : ↥(s : Set (Fin n → ℝ)) → Fin n → ℝ) := by
    have : (s : Set (Fin n → ℝ)) = range v := by simp [s]
    rw [this]
    exact hv.range
  let K : SimplicialComplex ℝ (Fin n → ℝ) :=
    SimplicialComplex.ofErase {t | t ⊆ s} (fun _ ht => hs.mono (Finset.coe_subset.2 ht))
      (fun _ _ h ht => Finset.Subset.trans h ht)
      (fun _ h₁ _ h₂ => (AffineIndependent.convexHull_inter (s := s) hs h₁ h₂).ge)
  refine ⟨K, (s.powerset.finite_toSet).subset fun t ht => Finset.mem_powerset.2 ht.1,
    fun x hx => mem_space_iff.2 ⟨s, ⟨Finset.Subset.refl s,
      (Finset.univ_nonempty.image v).ne_empty⟩, ?_⟩⟩
  rw [mem_Icc, Pi.le_def, Pi.le_def] at hx
  set c : ℝ := (2 * n + 1) * a with hcdef
  have hsum : ∑ i, (x i + a) / c ≤ 1 := by
    rw [← Finset.sum_div, div_le_one hc]
    calc ∑ i, (x i + a) ≤ ∑ _i : Fin n, 2 * a :=
          Finset.sum_le_sum fun i _ => by linarith [hx.2 i]
      _ ≤ c := by simp [hcdef]; nlinarith
  have hmem : ∀ o, v o ∈ convexHull ℝ (s : Set (Fin n → ℝ)) := fun o =>
    subset_convexHull ℝ _ (by simp [s])
  have key : x = ∑ o, (o.elim (1 - ∑ i, (x i + a) / c) fun i => (x i + a) / c) • v o := by
    funext j
    simp only [Fintype.sum_option, Option.elim, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      v, smul_eq_mul]
    simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Pi.single_apply]
    field_simp
    ring
  rw [key]
  refine (convex_convexHull ℝ _).sum_mem (fun o _ => ?_) ?_ fun o _ => hmem o
  · cases o with
    | none => simpa using hsum
    | some i => exact div_nonneg (by linarith [hx.1 i, abs_nonneg R]) hc.le
  · simp [Fintype.sum_option]

/-- A box has finite triangulations on whose simplices given functionals keep one sign. -/
theorem exists_space_eq_Icc (a b : Fin n → ℝ) {L : Set ((Fin n → ℝ) →ᵃ[ℝ] ℝ)} (hL : L.Finite) :
    ∃ T : SimplicialComplex ℝ (Fin n → ℝ), T.faces.Finite ∧ T.space = Icc a b ∧
      ∀ σ ∈ T.faces, ∀ ℓ ∈ L, (∀ x ∈ convexHull ℝ (σ : Set (Fin n → ℝ)), 0 ≤ ℓ x) ∨
        (∀ x ∈ convexHull ℝ (σ : Set (Fin n → ℝ)), ℓ x ≤ 0) := by
  obtain ⟨K, hK, hKs⟩ := exists_simplex_superset_box n (‖a‖ + ‖b‖)
  let p : Fin n ⊕ Fin n → (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
    Sum.elim (fun i => (LinearMap.proj i).toAffineMap - AffineMap.const ℝ _ (a i))
      fun i => AffineMap.const ℝ _ (b i) - (LinearMap.proj i).toAffineMap
  obtain ⟨T, hT, hsp, hsign⟩ :=
    exists_space_eq_inter_halfSpaces K hK (finite_range p) hL
  refine ⟨T, hT, hsp.trans ?_, hsign⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, forall_mem_range, Sum.forall]
  simp [p, Pi.le_def, sub_nonneg]
  intro h1 h2
  refine hKs ?_
  rw [mem_Icc, Pi.le_def, Pi.le_def]
  have hA : ∀ i, |a i| ≤ ‖a‖ := fun i => norm_le_pi_norm a i
  have hB : ∀ i, |b i| ≤ ‖b‖ := fun i => norm_le_pi_norm b i
  have h0 : |‖a‖ + ‖b‖| = ‖a‖ + ‖b‖ := abs_of_nonneg (by positivity)
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> rw [h0] <;>
    nlinarith [h1 i, h2 i, hA i, hB i, abs_le.1 (hA i), abs_le.1 (hB i), norm_nonneg a,
      norm_nonneg b]

/-- A box is a compact polyhedron. -/
theorem isCompactPolyhedron_Icc (a b : Fin n → ℝ) : IsCompactPolyhedron (Icc a b) := by
  obtain ⟨T, hT, hsp, -⟩ := exists_space_eq_Icc a b (L := ∅) finite_empty
  exact ⟨T, hT, hsp⟩

end Box

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- A map that is affine on the sign cells of finitely many functionals is PL on a complex whose
simplices respect the signs. -/
theorem isPLMap_of_eqOn_cells (T : SimplicialComplex ℝ E) (hT : T.faces.Finite) (f : E → F)
    (hf : ∀ σ ∈ T.faces, ∃ g : E →ᵃ[ℝ] F, EqOn f g (convexHull ℝ (σ : Set E))) :
    T.IsPLMap fun x => f x :=
  ⟨hT, T, hT, rfl, fun σ hσ => (hf σ hσ).imp fun _ hg _ hx => hg hx⟩

end Geometry.SimplicialComplex
