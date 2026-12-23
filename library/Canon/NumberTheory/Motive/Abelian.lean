import Canon.AlgebraicGeometry.HodgeStructure.Polarization
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic

noncomputable section

universe u

open CategoryTheory TensorProduct DirectSum

/-- The summand inclusion `H*(V, ℚ) → H*(V ⊔ V', ℚ)`: the class of `Vᵢ` goes to the class of the
component `Sum.inl i` of `V ⊔ V'`.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
def HodgeStructure.AbelianVarietyCohomology.sumInl {ι ι' : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (c : HodgeStructure.AbelianVarietyCohomology ι)
    (c' : HodgeStructure.AbelianVarietyCohomology ι') :
    (⨁ i, ExteriorAlgebra ℚ (c.cohomologyOne i).obj) →ₗ[ℚ]
      ⨁ k, ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj :=
  toModule ℚ ι _ fun i => lof ℚ (ι ⊕ ι')
    (fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj) (Sum.inl i)

/-- The summand inclusion `H*(V', ℚ) → H*(V ⊔ V', ℚ)`: the class of `V'ⱼ` goes to the class of the
component `Sum.inr j` of `V ⊔ V'`.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
def HodgeStructure.AbelianVarietyCohomology.sumInr {ι ι' : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (c : HodgeStructure.AbelianVarietyCohomology ι)
    (c' : HodgeStructure.AbelianVarietyCohomology ι') :
    (⨁ j, ExteriorAlgebra ℚ (c'.cohomologyOne j).obj) →ₗ[ℚ]
      ⨁ k, ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj :=
  toModule ℚ ι' _ fun j => lof ℚ (ι ⊕ ι')
    (fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj) (Sum.inr j)

/-- The restriction `H*(V ⊔ V', ℚ) → H*(V, ℚ)` to the summand `V`: it kills the components of `V'`.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
def HodgeStructure.AbelianVarietyCohomology.sumFst {ι ι' : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (c : HodgeStructure.AbelianVarietyCohomology ι)
    (c' : HodgeStructure.AbelianVarietyCohomology ι') :
    (⨁ k, ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj) →ₗ[ℚ]
      ⨁ i, ExteriorAlgebra ℚ (c.cohomologyOne i).obj :=
  toModule ℚ (ι ⊕ ι') _ fun k => Sum.rec
    (motive := fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj →ₗ[ℚ]
      ⨁ i, ExteriorAlgebra ℚ (c.cohomologyOne i).obj)
    (fun i => lof ℚ ι (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) i) (fun _ => 0) k

/-- The restriction `H*(V ⊔ V', ℚ) → H*(V', ℚ)` to the summand `V'`: it kills the components of
`V`.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
def HodgeStructure.AbelianVarietyCohomology.sumSnd {ι ι' : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (c : HodgeStructure.AbelianVarietyCohomology ι)
    (c' : HodgeStructure.AbelianVarietyCohomology ι') :
    (⨁ k, ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj) →ₗ[ℚ]
      ⨁ j, ExteriorAlgebra ℚ (c'.cohomologyOne j).obj :=
  toModule ℚ (ι ⊕ ι') _ fun k => Sum.rec
    (motive := fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj →ₗ[ℚ]
      ⨁ j, ExteriorAlgebra ℚ (c'.cohomologyOne j).obj)
    (fun _ => 0) (fun j => lof ℚ ι' (fun j => ExteriorAlgebra ℚ (c'.cohomologyOne j).obj) j) k

/-- `H*(V ⊔ V', ℚ) = H*(V, ℚ) ⊕ H*(V', ℚ)` for the disjoint union of `V = ⊔ᵢ Vᵢ` and
`V' = ⊔ⱼ V'ⱼ`: the components of `V ⊔ V'` are indexed by `ι ⊕ ι'`, and `H*(V ⊔ V')^{p,q}` is the
set of classes whose two restrictions lie in `H*(V)^{p,q}` and `H*(V')^{p,q}`.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
def HodgeStructure.AbelianVarietyCohomology.sum {ι ι' : Type u} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (c : HodgeStructure.AbelianVarietyCohomology ι)
    (c' : HodgeStructure.AbelianVarietyCohomology ι') :
    HodgeStructure.AbelianVarietyCohomology (ι ⊕ ι') :=
  let F := fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj
  let pl : (⨁ k, F k) →ₗ[ℚ] ⨁ i, ExteriorAlgebra ℚ (c.cohomologyOne i).obj := c.sumFst c'
  let pr : (⨁ k, F k) →ₗ[ℚ] ⨁ i, ExteriorAlgebra ℚ (c'.cohomologyOne i).obj := c.sumSnd c'
  let inl : (⨁ i, ExteriorAlgebra ℚ (c.cohomologyOne i).obj) →ₗ[ℚ] ⨁ k, F k := c.sumInl c'
  let inr : (⨁ i, ExteriorAlgebra ℚ (c'.cohomologyOne i).obj) →ₗ[ℚ] ⨁ k, F k := c.sumInr c'
  have hinl : ∀ i (y : ExteriorAlgebra ℚ (c.cohomologyOne i).obj),
      inl (lof ℚ ι (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) i y) =
        lof ℚ (ι ⊕ ι') F (Sum.inl i) y := fun i y =>
    toModule_lof ℚ (M := fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) i y
  have hinr : ∀ i (y : ExteriorAlgebra ℚ (c'.cohomologyOne i).obj),
      inr (lof ℚ ι' (fun i => ExteriorAlgebra ℚ (c'.cohomologyOne i).obj) i y) =
        lof ℚ (ι ⊕ ι') F (Sum.inr i) y := fun i y =>
    toModule_lof ℚ (M := fun i => ExteriorAlgebra ℚ (c'.cohomologyOne i).obj) i y
  have hpll : ∀ i (y : F (Sum.inl i)), pl (lof ℚ (ι ⊕ ι') F (Sum.inl i) y) =
      lof ℚ ι (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) i y := fun i y =>
    toModule_lof ℚ (M := F) (Sum.inl i) y
  have hplr : ∀ i (y : F (Sum.inr i)), pl (lof ℚ (ι ⊕ ι') F (Sum.inr i) y) = 0 := fun i y =>
    toModule_lof ℚ (M := F) (Sum.inr i) y
  have hprl : ∀ i (y : F (Sum.inl i)), pr (lof ℚ (ι ⊕ ι') F (Sum.inl i) y) = 0 := fun i y =>
    toModule_lof ℚ (M := F) (Sum.inl i) y
  have hprr : ∀ i (y : F (Sum.inr i)), pr (lof ℚ (ι ⊕ ι') F (Sum.inr i) y) =
      lof ℚ ι' (fun i => ExteriorAlgebra ℚ (c'.cohomologyOne i).obj) i y := fun i y =>
    toModule_lof ℚ (M := F) (Sum.inr i) y
  have hC : ∀ {M N P : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
      [AddCommGroup P] [Module ℚ P] (f : M →ₗ[ℚ] N) (g : N →ₗ[ℚ] P) (h : M →ₗ[ℚ] P), g ∘ₗ f = h →
        ∀ x, g.baseChange ℂ (f.baseChange ℂ x) = h.baseChange ℂ x := fun f g h H x => by
    rw [← H, LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hsplit : ∀ z, inl.baseChange ℂ (pl.baseChange ℂ z) + inr.baseChange ℂ (pr.baseChange ℂ z) =
      z := fun z => by
    have h : inl ∘ₗ pl + inr ∘ₗ pr = LinearMap.id := by
      refine DirectSum.linearMap_ext ℚ fun k => ?_
      rcases k with i | i <;> refine LinearMap.ext fun y => ?_
      · exact (congrArg₂ (· + ·) ((congrArg inl (hpll i y)).trans (hinl i y))
          ((congrArg inr (hprl i y)).trans (map_zero inr))).trans (add_zero _)
      · exact (congrArg₂ (· + ·) ((congrArg inl (hplr i y)).trans (map_zero inl))
          ((congrArg inr (hprr i y)).trans (hinr i y))).trans (zero_add _)
    have h' := LinearMap.congr_fun (congrArg (LinearMap.baseChange ℂ) h) z
    rwa [LinearMap.baseChange_add, LinearMap.add_apply, LinearMap.baseChange_comp,
      LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.baseChange_id, LinearMap.id_apply] at h'
  have hpl : ∀ x, pl.baseChange ℂ (inl.baseChange ℂ x) = x := fun x => by
    rw [hC inl pl LinearMap.id (DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun y =>
      (congrArg pl (hinl i y)).trans (hpll i y)), LinearMap.baseChange_id, LinearMap.id_apply]
  have hpr : ∀ x, pr.baseChange ℂ (inl.baseChange ℂ x) = 0 := fun x => by
    rw [hC inl pr 0 (DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun y =>
      (congrArg pr (hinl i y)).trans (hprl i y)), LinearMap.baseChange_zero, LinearMap.zero_apply]
  have hpl' : ∀ x, pl.baseChange ℂ (inr.baseChange ℂ x) = 0 := fun x => by
    rw [hC inr pl 0 (DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun y =>
      (congrArg pl (hinr i y)).trans (hplr i y)), LinearMap.baseChange_zero, LinearMap.zero_apply]
  have hpr' : ∀ x, pr.baseChange ℂ (inr.baseChange ℂ x) = x := fun x => by
    rw [hC inr pr LinearMap.id (DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun y =>
      (congrArg pr (hinr i y)).trans (hprr i y)), LinearMap.baseChange_id, LinearMap.id_apply]
  { cohomologyOne := Sum.elim c.cohomologyOne c'.cohomologyOne
    type_subset := fun
      | .inl i => c.type_subset i
      | .inr i => c'.type_subset i
    hodge :=
      { component := fun pq => (c.hodge.component pq).comap (pl.baseChange ℂ) ⊓
          (c'.hodge.component pq).comap (pr.baseChange ℂ)
        isInternal := by
          have hc := (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 c.hodge.isInternal
          have hc' := (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 c'.hodge.isInternal
          rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
          refine ⟨fun pq => Submodule.disjoint_def.2 fun z hz hz' => ?_,
            Submodule.eq_top_iff'.2 fun z => ?_⟩
          · have h1 : pl.baseChange ℂ z ∈ ⨆ (j : ℤ × ℤ) (_ : j ≠ pq), c.hodge.component j :=
              (iSup₂_le fun j hj => inf_le_left.trans (Submodule.comap_mono (le_iSup₂_of_le
                (f := fun j (_ : j ≠ pq) => c.hodge.component j) j hj le_rfl)) :
                  _ ≤ Submodule.comap (pl.baseChange ℂ) _) hz'
            have h2 : pr.baseChange ℂ z ∈ ⨆ (j : ℤ × ℤ) (_ : j ≠ pq), c'.hodge.component j :=
              (iSup₂_le fun j hj => inf_le_right.trans (Submodule.comap_mono (le_iSup₂_of_le
                (f := fun j (_ : j ≠ pq) => c'.hodge.component j) j hj le_rfl)) :
                  _ ≤ Submodule.comap (pr.baseChange ℂ) _) hz'
            rw [← hsplit z, Submodule.disjoint_def.1 (hc.1 pq) _ (Submodule.mem_inf.1 hz).1 h1,
              Submodule.disjoint_def.1 (hc'.1 pq) _ (Submodule.mem_inf.1 hz).2 h2, map_zero,
              map_zero, add_zero]
          · have hl : ∀ w ∈ ⨆ pq, c.hodge.component pq, inl.baseChange ℂ w ∈ ⨆ pq,
                (c.hodge.component pq).comap (pl.baseChange ℂ) ⊓
                  (c'.hodge.component pq).comap (pr.baseChange ℂ) := fun w hw => by
              refine Submodule.iSup_induction _ (motive := fun w => inl.baseChange ℂ w ∈ ⨆ pq,
                (c.hodge.component pq).comap (pl.baseChange ℂ) ⊓
                  (c'.hodge.component pq).comap (pr.baseChange ℂ)) hw
                (fun pq w hw => Submodule.mem_iSup_of_mem pq (Submodule.mem_inf.2 ⟨?_, ?_⟩))
                (by rw [map_zero]; exact zero_mem _) fun w w' hw hw' => by
                  rw [map_add]; exact add_mem hw hw'
              · rwa [Submodule.mem_comap, hpl]
              · rw [Submodule.mem_comap, hpr]; exact zero_mem _
            have hr : ∀ w ∈ ⨆ pq, c'.hodge.component pq, inr.baseChange ℂ w ∈ ⨆ pq,
                (c.hodge.component pq).comap (pl.baseChange ℂ) ⊓
                  (c'.hodge.component pq).comap (pr.baseChange ℂ) := fun w hw => by
              refine Submodule.iSup_induction _ (motive := fun w => inr.baseChange ℂ w ∈ ⨆ pq,
                (c.hodge.component pq).comap (pl.baseChange ℂ) ⊓
                  (c'.hodge.component pq).comap (pr.baseChange ℂ)) hw
                (fun pq w hw => Submodule.mem_iSup_of_mem pq (Submodule.mem_inf.2 ⟨?_, ?_⟩))
                (by rw [map_zero]; exact zero_mem _) fun w w' hw hw' => by
                  rw [map_add]; exact add_mem hw hw'
              · rw [Submodule.mem_comap, hpl']; exact zero_mem _
              · rwa [Submodule.mem_comap, hpr']
            rw [← hsplit z]
            exact add_mem (hl _ (hc.2 ▸ Submodule.mem_top)) (hr _ (hc'.2 ▸ Submodule.mem_top))
        conj_mem := fun p q x hx => by
          have hnat : ∀ {M N : Type u} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
              [Module ℚ N] (f : M →ₗ[ℚ] N) (x : ℂ ⊗[ℚ] M), f.baseChange ℂ
                (TensorProduct.complexConj ℚ M x) =
                  TensorProduct.complexConj ℚ N (f.baseChange ℂ x) := fun f x => by
            induction x using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | tmul a v => rfl
            | add y y' hy hy' => simp only [map_add, hy, hy']
          refine Submodule.mem_inf.2 ⟨?_, ?_⟩ <;> rw [Submodule.mem_comap, hnat]
          · exact c.hodge.conj_mem p q _ (Submodule.mem_inf.1 hx).1
          · exact c'.hodge.conj_mem p q _ (Submodule.mem_inf.1 hx).2 }
    component_eq := fun pq => by
      show (c.hodge.component pq).comap (pl.baseChange ℂ) ⊓
        (c'.hodge.component pq).comap (pr.baseChange ℂ) = _
      apply le_antisymm
      · intro z hz
        obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hz
        rw [Submodule.mem_comap, c.component_eq] at h1
        rw [Submodule.mem_comap, c'.component_eq] at h2
        rw [← hsplit z]
        refine add_mem (Submodule.mem_comap.1 ((Submodule.span_le (p := (Submodule.span ℂ _).comap
          (inl.baseChange ℂ))).2 ?_ h1)) (Submodule.mem_comap.1 ((Submodule.span_le
            (p := (Submodule.span ℂ _).comap (inr.baseChange ℂ))).2 ?_ h2))
        · rintro _ ⟨i, l, hl, hsum, rfl⟩
          refine Submodule.subset_span ⟨Sum.inl i, l, hl, hsum, ?_⟩
          have H : inl ∘ₗ lof ℚ ι (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) i =
            lof ℚ (ι ⊕ ι') F (Sum.inl i) := LinearMap.ext (hinl i)
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          exact LinearMap.congr_fun (congrArg (LinearMap.baseChange ℂ) H) _
        · rintro _ ⟨i, l, hl, hsum, rfl⟩
          refine Submodule.subset_span ⟨Sum.inr i, l, hl, hsum, ?_⟩
          have H : inr ∘ₗ lof ℚ ι' (fun i => ExteriorAlgebra ℚ (c'.cohomologyOne i).obj) i =
            lof ℚ (ι ⊕ ι') F (Sum.inr i) := LinearMap.ext (hinr i)
          rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
          exact LinearMap.congr_fun (congrArg (LinearMap.baseChange ℂ) H) _
      · rw [Submodule.span_le]
        rintro _ ⟨k, l, hl, hsum, rfl⟩
        rcases k with i | i <;> refine Submodule.mem_inf.2 ⟨?_, ?_⟩ <;>
          rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
        · rw [show pl ∘ₗ lof ℚ (ι ⊕ ι') F (Sum.inl i) = lof ℚ ι
            (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) i from
              LinearMap.ext (hpll i), c.component_eq]
          exact Submodule.subset_span ⟨i, l, hl, hsum, rfl⟩
        · rw [show pr ∘ₗ lof ℚ (ι ⊕ ι') F (Sum.inl i) = 0 from LinearMap.ext (hprl i),
            LinearMap.baseChange_zero, LinearMap.zero_apply]
          exact zero_mem _
        · rw [show pl ∘ₗ lof ℚ (ι ⊕ ι') F (Sum.inr i) = 0 from LinearMap.ext (hplr i),
            LinearMap.baseChange_zero, LinearMap.zero_apply]
          exact zero_mem _
        · rw [show pr ∘ₗ lof ℚ (ι ⊕ ι') F (Sum.inr i) = lof ℚ ι'
            (fun i => ExteriorAlgebra ℚ (c'.cohomologyOne i).obj) i from
              LinearMap.ext (hprr i), c'.component_eq]
          exact Submodule.subset_span ⟨i, l, hl, hsum, rfl⟩ }

/-- An abelian motive `(V, e, m)` over `ℂ`: `V` a variety whose connected components `Vᵢ` are
abelian varieties (given by `H*(V, ℚ) = ⊕ᵢ ⋀ H¹(Vᵢ, ℚ)` with its Hodge structure), `e` an
idempotent Hodge endomorphism of `H*(V, ℚ)`, and `m ∈ ℤ` a Tate twist.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
structure AbelianMotive where
  /-- The connected components of `V`. -/
  index : Type u
  [fintype : Fintype index]
  [decidableEq : DecidableEq index]
  /-- `H*(V, ℚ)` with its Hodge structure. -/
  cohomology : HodgeStructure.AbelianVarietyCohomology index
  /-- The idempotent `e`, a Hodge endomorphism of `H*(V, ℚ)`. -/
  e : HodgeStructure.Hom cohomology.hodge cohomology.hodge
  /-- `e² = e`. -/
  isIdempotentElem : IsIdempotentElem e.toLinearMap
  /-- The Tate twist. -/
  m : ℤ

namespace AbelianMotive

attribute [instance] fintype decidableEq

/-- A morphism `(V, e, m) → (V', e', m')` of abelian motives: `e' ∘ f ∘ e` for a Hodge morphism
`f : H*(V, ℚ)(m) → H*(V', ℚ)(m')`, i.e. a Hodge morphism `g` with `g ∘ e = g = e' ∘ g`.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
@[ext]
structure Hom (M N : AbelianMotive.{u}) where
  /-- The Hodge morphism `g = e' ∘ f ∘ e`. -/
  hom : HodgeStructure.Hom (M.cohomology.hodge.twist M.m) (N.cohomology.hodge.twist N.m)
  /-- `g ∘ e = g`. -/
  comp_e : hom.toLinearMap ∘ₗ M.e.toLinearMap = hom.toLinearMap
  /-- `e' ∘ g = g`. -/
  e_comp : N.e.toLinearMap ∘ₗ hom.toLinearMap = hom.toLinearMap

/-- The category `AM` of abelian motives; the identity of `(V, e, m)` is `e`.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
instance category : Category.{u} AbelianMotive.{u} where
  Hom := Hom
  id M := ⟨⟨M.e.toLinearMap, fun pq x hx => M.e.map_component (pq + (M.m, M.m)) x hx⟩,
    M.isIdempotentElem, M.isIdempotentElem⟩
  comp f g := ⟨g.hom.comp f.hom, by
      change (_ ∘ₗ _) ∘ₗ _ = _ ∘ₗ _; rw [LinearMap.comp_assoc, f.comp_e],
    by change _ ∘ₗ (_ ∘ₗ _) = _ ∘ₗ _; rw [← LinearMap.comp_assoc, g.e_comp]⟩
  id_comp f := Hom.ext (HodgeStructure.Hom.ext f.comp_e)
  comp_id f := Hom.ext (HodgeStructure.Hom.ext f.e_comp)
  assoc _ _ _ := Hom.ext (HodgeStructure.Hom.ext (LinearMap.comp_assoc _ _ _).symm)

/-- Morphisms `(V, e, m) → (V', e', m')` form an additive group: sums and negatives of Hodge
morphisms `g` with `g ∘ e = g = e' ∘ g` are again such (transported from the subspace of such `g`).
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
instance addCommGroup (M N : AbelianMotive.{u}) : AddCommGroup (Hom M N) :=
  ((⟨fun f => ⟨f.hom, f.comp_e, f.e_comp⟩, fun g => ⟨g.1, g.2.1, g.2.2⟩, fun _ => rfl,
    fun _ => rfl⟩ : Hom M N ≃ (⟨⟨⟨{g | g.toLinearMap ∘ₗ M.e.toLinearMap = g.toLinearMap ∧
      N.e.toLinearMap ∘ₗ g.toLinearMap = g.toLinearMap},
    fun {g g'} hg hg' => ⟨(LinearMap.add_comp _ _ _).trans (by rw [hg.1, hg'.1]; rfl),
      (LinearMap.comp_add _ _ _).trans (by rw [hg.2, hg'.2]; rfl)⟩⟩,
    ⟨LinearMap.zero_comp _, LinearMap.comp_zero _⟩⟩,
    fun c {g} hg => ⟨(LinearMap.smul_comp _ _ _).trans (by rw [hg.1]; rfl),
      (LinearMap.comp_smul _ _ _).trans (by rw [hg.2]; rfl)⟩⟩ : Submodule ℚ (HodgeStructure.Hom
        (M.cohomology.hodge.twist M.m) (N.cohomology.hodge.twist N.m))))).addCommGroup

/-- Morphisms `(V, e, m) → (V', e', m')` form a `ℚ`-vector space: rational multiples of Hodge
morphisms `g` with `g ∘ e = g = e' ∘ g` are again such.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
instance homModule (M N : AbelianMotive.{u}) : Module ℚ (Hom M N) :=
  ((⟨fun f => ⟨f.hom, f.comp_e, f.e_comp⟩, fun g => ⟨g.1, g.2.1, g.2.2⟩, fun _ => rfl,
    fun _ => rfl⟩ : Hom M N ≃ (⟨⟨⟨{g | g.toLinearMap ∘ₗ M.e.toLinearMap = g.toLinearMap ∧
      N.e.toLinearMap ∘ₗ g.toLinearMap = g.toLinearMap},
    fun {g g'} hg hg' => ⟨(LinearMap.add_comp _ _ _).trans (by rw [hg.1, hg'.1]; rfl),
      (LinearMap.comp_add _ _ _).trans (by rw [hg.2, hg'.2]; rfl)⟩⟩,
    ⟨LinearMap.zero_comp _, LinearMap.comp_zero _⟩⟩,
    fun c {g} hg => ⟨(LinearMap.smul_comp _ _ _).trans (by rw [hg.1]; rfl),
      (LinearMap.comp_smul _ _ _).trans (by rw [hg.2]; rfl)⟩⟩ : Submodule ℚ (HodgeStructure.Hom
        (M.cohomology.hodge.twist M.m) (N.cohomology.hodge.twist N.m))))).module ℚ

/-- The category `AM` is preadditive: composition of morphisms of abelian motives is biadditive.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
instance preadditive : Preadditive AbelianMotive.{u} where
  homGroup M N := addCommGroup M N
  add_comp _ _ _ _ _ _ := Hom.ext (HodgeStructure.Hom.ext (LinearMap.comp_add _ _ _))
  comp_add _ _ _ _ _ _ := Hom.ext (HodgeStructure.Hom.ext (LinearMap.add_comp _ _ _))

/-- The category `AM` is `ℚ`-linear.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
instance linear : Linear ℚ AbelianMotive.{u} where
  homModule M N := homModule M N
  smul_comp _ _ _ _ _ _ := Hom.ext (HodgeStructure.Hom.ext (LinearMap.comp_smul _ _ _))
  comp_smul _ _ _ _ _ _ := Hom.ext (HodgeStructure.Hom.ext (LinearMap.smul_comp _ _ _))

/-- The direct sum `(V, e, m) ⊕ (V', e', m) = (V ⊔ V', e + e', m)` of two abelian motives with
the same twist `m`.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose (preceding Proposition 9.1).
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-def-abelian-motive. -/
def sum (M N : AbelianMotive.{u}) (_h : M.m = N.m) : AbelianMotive.{u} :=
  let F := fun k => ExteriorAlgebra ℚ
    (Sum.elim M.cohomology.cohomologyOne N.cohomology.cohomologyOne k).obj
  let pl : (⨁ k, F k) →ₗ[ℚ] ⨁ i, ExteriorAlgebra ℚ (M.cohomology.cohomologyOne i).obj :=
    M.cohomology.sumFst N.cohomology
  let pr : (⨁ k, F k) →ₗ[ℚ] ⨁ i, ExteriorAlgebra ℚ (N.cohomology.cohomologyOne i).obj :=
    M.cohomology.sumSnd N.cohomology
  let inl : (⨁ i, ExteriorAlgebra ℚ (M.cohomology.cohomologyOne i).obj) →ₗ[ℚ] ⨁ k, F k :=
    M.cohomology.sumInl N.cohomology
  let inr : (⨁ i, ExteriorAlgebra ℚ (N.cohomology.cohomologyOne i).obj) →ₗ[ℚ] ⨁ k, F k :=
    M.cohomology.sumInr N.cohomology
  have hinl : ∀ i (y : ExteriorAlgebra ℚ (M.cohomology.cohomologyOne i).obj),
      inl (lof ℚ M.index (fun i => ExteriorAlgebra ℚ (M.cohomology.cohomologyOne i).obj) i y) =
        lof ℚ (M.index ⊕ N.index) F (Sum.inl i) y := fun i y =>
    toModule_lof ℚ (M := fun i => ExteriorAlgebra ℚ (M.cohomology.cohomologyOne i).obj) i y
  have hinr : ∀ i (y : ExteriorAlgebra ℚ (N.cohomology.cohomologyOne i).obj),
      inr (lof ℚ N.index (fun i => ExteriorAlgebra ℚ (N.cohomology.cohomologyOne i).obj) i y) =
        lof ℚ (M.index ⊕ N.index) F (Sum.inr i) y := fun i y =>
    toModule_lof ℚ (M := fun i => ExteriorAlgebra ℚ (N.cohomology.cohomologyOne i).obj) i y
  have hpl : ∀ x, pl (inl x) = x := LinearMap.congr_fun (show pl ∘ₗ inl = LinearMap.id from
    DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun y =>
      (congrArg pl (hinl i y)).trans (toModule_lof ℚ (M := F) (Sum.inl i) y))
  have hpr : ∀ x, pr (inl x) = 0 := LinearMap.congr_fun (show pr ∘ₗ inl = 0 from
    DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun y =>
      (congrArg pr (hinl i y)).trans (toModule_lof ℚ (M := F) (Sum.inl i) y))
  have hpl' : ∀ x, pl (inr x) = 0 := LinearMap.congr_fun (show pl ∘ₗ inr = 0 from
    DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun y =>
      (congrArg pl (hinr i y)).trans (toModule_lof ℚ (M := F) (Sum.inr i) y))
  have hpr' : ∀ x, pr (inr x) = x := LinearMap.congr_fun (show pr ∘ₗ inr = LinearMap.id from
    DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun y =>
      (congrArg pr (hinr i y)).trans (toModule_lof ℚ (M := F) (Sum.inr i) y))
  { index := M.index ⊕ N.index
    cohomology := M.cohomology.sum N.cohomology
    e := ⟨inl ∘ₗ M.e.toLinearMap ∘ₗ pl + inr ∘ₗ N.e.toLinearMap ∘ₗ pr, fun pq x hx => by
      have hl : pl ∘ₗ (inl ∘ₗ M.e.toLinearMap ∘ₗ pl + inr ∘ₗ N.e.toLinearMap ∘ₗ pr) =
          M.e.toLinearMap ∘ₗ pl := LinearMap.ext fun z => by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hpl, hpl', add_zero]
      have hr : pr ∘ₗ (inl ∘ₗ M.e.toLinearMap ∘ₗ pl + inr ∘ₗ N.e.toLinearMap ∘ₗ pr) =
          N.e.toLinearMap ∘ₗ pr := LinearMap.ext fun z => by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hpr, hpr', zero_add]
      have h1 : pl.baseChange ℂ x ∈ M.cohomology.hodge.component pq := hx.1
      have h2 : pr.baseChange ℂ x ∈ N.cohomology.hodge.component pq := hx.2
      have g1 : pl.baseChange ℂ ((inl ∘ₗ M.e.toLinearMap ∘ₗ pl + inr ∘ₗ N.e.toLinearMap ∘ₗ pr
          ).baseChange ℂ x) ∈ M.cohomology.hodge.component pq := by
        have e1 := congrArg (LinearMap.baseChange ℂ) hl
        rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at e1
        exact (congrArg (· ∈ M.cohomology.hodge.component pq) (LinearMap.congr_fun e1 x)).mpr
          (M.e.map_component pq _ h1)
      have g2 : pr.baseChange ℂ ((inl ∘ₗ M.e.toLinearMap ∘ₗ pl + inr ∘ₗ N.e.toLinearMap ∘ₗ pr
          ).baseChange ℂ x) ∈ N.cohomology.hodge.component pq := by
        have e1 := congrArg (LinearMap.baseChange ℂ) hr
        rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at e1
        exact (congrArg (· ∈ N.cohomology.hodge.component pq) (LinearMap.congr_fun e1 x)).mpr
          (N.e.map_component pq _ h2)
      exact ⟨g1, g2⟩⟩
    isIdempotentElem := show (inl ∘ₗ M.e.toLinearMap ∘ₗ pl + inr ∘ₗ N.e.toLinearMap ∘ₗ pr) ∘ₗ
        (inl ∘ₗ M.e.toLinearMap ∘ₗ pl + inr ∘ₗ N.e.toLinearMap ∘ₗ pr) =
          inl ∘ₗ M.e.toLinearMap ∘ₗ pl + inr ∘ₗ N.e.toLinearMap ∘ₗ pr from
      LinearMap.ext fun (z : ⨁ k, F k) => by
        have hM := LinearMap.congr_fun M.isIdempotentElem (pl z)
        have hN := LinearMap.congr_fun N.isIdempotentElem (pr z)
        simp only [Module.End.mul_apply] at hM hN
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, hpl, hpl', hpr, hpr',
          map_zero, add_zero, zero_add, hM, hN]
    m := M.m }

/-- The motive `h^i(V) = (V, e_i, 0)`, `e_i` the projection of `H*(V, ℚ) = ⊕ⱼ ⋀ H¹(Vⱼ, ℚ)` onto
`H^i(V, ℚ) = ⊕ⱼ ⋀^i H¹(Vⱼ, ℚ)`; for `V = A` an abelian variety (`ι = Unit`), `h^i(A)`.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose, unnumbered.
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-con-motive-h-i-a-of-an-abelian-variety. -/
def ofDegree {ι : Type u} [Fintype ι] [DecidableEq ι]
    (c : HodgeStructure.AbelianVarietyCohomology ι) (i : ℕ) : AbelianMotive.{u} where
  index := ι
  cohomology := c
  e := ⟨DirectSum.lmap fun j => GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj) i,
    fun pq x hx => by
      have hι : ∀ j (w : (c.cohomologyOne j).obj), ExteriorAlgebra.ι ℚ w ∈ ⋀[ℚ]^1 _ := fun j w => by
        simpa only [pow_one] using LinearMap.mem_range_self _ w
      have hmul : ∀ j (x : ℂ ⊗[ℚ] (c.cohomologyOne j).obj) y (r : ℕ),
          (GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj) r).baseChange ℂ
            ((ExteriorAlgebra.ι ℚ).baseChange ℂ x * y) = if 1 ≤ r then
              (ExteriorAlgebra.ι ℚ).baseChange ℂ x *
                (GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj)
                  (r - 1)).baseChange ℂ y else 0 := fun j x y r => by
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero, zero_mul, ite_self]
        | add x x' hx hx' =>
          simp only [map_add, add_mul, hx, hx']; split_ifs <;> simp only [add_zero]
        | tmul a w =>
          induction y using TensorProduct.induction_on with
          | zero => simp only [LinearMap.baseChange_tmul, mul_zero, map_zero, ite_self]
          | add y y' hy hy' =>
            simp only [mul_add, map_add, hy, hy']
            split_ifs <;> simp only [LinearMap.baseChange_tmul, add_zero]
          | tmul b z =>
            simp only [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              GradedAlgebra.proj_apply]
            rw [DirectSum.coe_decompose_mul_of_left_mem
              (𝒜 := fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj) (a_mem := hι j w) (n := r)]
            split_ifs <;> simp only [tmul_zero]
      have key : ∀ j (L : List ((ℤ × ℤ) × (ℂ ⊗[ℚ] (c.cohomologyOne j).obj))) (r : ℕ),
          (GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj) r).baseChange ℂ
            (L.map fun a => (ExteriorAlgebra.ι ℚ).baseChange ℂ a.2).prod =
          if L.length = r then (L.map fun a => (ExteriorAlgebra.ι ℚ).baseChange ℂ a.2).prod
            else 0 := fun j L => by
        induction L with
        | nil =>
          intro r
          rw [List.map_nil, List.prod_nil, List.length_nil, Algebra.TensorProduct.one_def,
            LinearMap.baseChange_tmul, GradedAlgebra.proj_apply]
          rcases r with _ | r
          · rw [DirectSum.decompose_of_mem_same (hx := SetLike.one_mem_graded _), if_pos rfl]
          · rw [DirectSum.decompose_of_mem_ne (hx := SetLike.one_mem_graded _) (hij := by omega),
              if_neg (by omega), TensorProduct.tmul_zero]
        | cons a L ih =>
          intro r
          rw [List.map_cons, List.prod_cons, hmul, List.length_cons]
          rcases r with _ | r
          · simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte, Nat.add_eq_zero_iff,
              List.length_eq_zero_iff, and_false]
          · simp only [show 1 ≤ r + 1 by omega, if_true, Nat.add_sub_cancel, ih r,
              Nat.add_right_cancel_iff]
            split_ifs <;> simp only [mul_zero]
      rw [c.component_eq] at hx ⊢
      refine (Submodule.span_le (p := (Submodule.span ℂ _).comap
        ((DirectSum.lmap _).baseChange ℂ))).2 ?_ hx
      rintro _ ⟨j, l, hl, hsum, rfl⟩
      have hcomp : DirectSum.lmap (fun j => GradedAlgebra.proj (fun n : ℕ =>
          ⋀[ℚ]^n (c.cohomologyOne j).obj) i) ∘ₗ DirectSum.lof ℚ ι
            (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) j = DirectSum.lof ℚ ι
              (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) j ∘ₗ GradedAlgebra.proj
                (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj) i :=
        LinearMap.ext fun y => by simp only [LinearMap.comp_apply, DirectSum.lmap_lof]
      have hc := LinearMap.congr_fun (congrArg (LinearMap.baseChange ℂ) hcomp)
        (l.map fun a => (ExteriorAlgebra.ι ℚ).baseChange ℂ a.2).prod
      simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at hc
      rw [SetLike.mem_coe, Submodule.mem_comap, hc, key]
      split_ifs
      · exact Submodule.subset_span ⟨j, l, hl, hsum, rfl⟩
      · rw [map_zero]; exact zero_mem _⟩
  isIdempotentElem := by
    refine DirectSum.linearMap_ext (R := ℚ) fun j => LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, Module.End.mul_apply, DirectSum.lmap_lof,
      GradedAlgebra.proj_apply]
    rw [DirectSum.decompose_of_mem_same (hx := SetLike.coe_mem _)]
  m := 0

/-- The Hodge realization `H(V, e, m) = e·H*(V, ℚ)(m)`: the Hodge structure on `e H*(V, ℚ)`
induced by the Tate twist `H*(V, ℚ)(m) = H*(V, ℚ) ⊗ ℚ(m)`, `H(V, e, m)^{p,q} = eH*(V)(m) ∩
H*(V)^{p+m,q+m}` (a sub-Hodge structure, `e` being a Hodge idempotent).
See more: Clay Math. Proc. 4 (Milne), p. 329, prose, unnumbered.
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-con-hodge-realization-h-v-e-m-of-an-abelian-motive. -/
def realization (M : AbelianMotive.{u}) : HodgeStructure ℚ (LinearMap.range M.e.toLinearMap) where
  component pq := ((M.cohomology.hodge.twist M.m).component pq).comap
    ((LinearMap.range M.e.toLinearMap).subtype.baseChange ℂ)
  isInternal := by
    let s := (LinearMap.range M.e.toLinearMap).subtype
    let r := M.e.toLinearMap.rangeRestrict
    have hrs : r ∘ₗ s = LinearMap.id := LinearMap.ext fun ⟨_, z, hz⟩ => Subtype.ext (by
      subst hz; exact LinearMap.congr_fun M.isIdempotentElem z)
    have hr : ∀ y, r.baseChange ℂ (s.baseChange ℂ y) = y := fun y => by
      rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hrs, LinearMap.baseChange_id,
        LinearMap.id_apply]
    have hsr : s ∘ₗ r = M.e.toLinearMap := LinearMap.ext fun _ => rfl
    have hI := (isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      (M.cohomology.hodge.twist M.m).isInternal
    rw [isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun pq => Submodule.disjoint_def.2 fun z hz hz' => ?_,
      Submodule.eq_top_iff'.2 fun z => ?_⟩
    · have hle : (⨆ (j : ℤ × ℤ) (_ : j ≠ pq), ((M.cohomology.hodge.twist M.m).component j).comap
          (s.baseChange ℂ)) ≤ (⨆ (j : ℤ × ℤ) (_ : j ≠ pq),
            (M.cohomology.hodge.twist M.m).component j).comap (s.baseChange ℂ) :=
        iSup₂_le fun j hj => Submodule.comap_mono (le_iSup₂_of_le
          (f := fun j (_ : j ≠ pq) => (M.cohomology.hodge.twist M.m).component j) j hj le_rfl)
      rw [← hr z, Submodule.disjoint_def.1 (hI.1 pq) _ hz (hle hz'), map_zero]
    · rw [← hr z]
      refine Submodule.iSup_induction _ (motive := fun y => r.baseChange ℂ y ∈ _)
        (hI.2 ▸ Submodule.mem_top : s.baseChange ℂ z ∈ ⨆ pq, _)
        (fun pq y hy => Submodule.mem_iSup_of_mem pq ?_) (by rw [map_zero]; exact zero_mem _)
        fun y y' hy hy' => by rw [map_add]; exact add_mem hy hy'
      rw [Submodule.mem_comap, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hsr]
      exact M.e.map_component (pq + (M.m, M.m)) y hy
  conj_mem p q x hx := by
    have hc : ∀ y : ℂ ⊗[ℚ] LinearMap.range M.e.toLinearMap, TensorProduct.complexConj ℚ _
        ((LinearMap.range M.e.toLinearMap).subtype.baseChange ℂ y) =
          (LinearMap.range M.e.toLinearMap).subtype.baseChange ℂ
            (TensorProduct.complexConj ℚ (LinearMap.range M.e.toLinearMap) y) := fun y => by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul a v => rfl
      | add y y' hy hy' => simp only [map_add, hy, hy']
    rw [Submodule.mem_comap, ← hc]
    exact (M.cohomology.hodge.twist M.m).conj_mem p q _ hx

/-- The Hodge realization `H(f) : H(V, e, m) → H(V', e', m')` of a morphism of abelian motives:
the restriction of `f = e' ∘ f ∘ e : H*(V, ℚ)(m) → H*(V', ℚ)(m')` to `e H*(V, ℚ)`.
See more: Clay Math. Proc. 4 (Milne), p. 329, prose, unnumbered.
See more: Milne, *Introduction to Shimura Varieties*, §9, p. 90, prose.
Catalogue: nt-con-hodge-realization-h-v-e-m-of-an-abelian-motive. -/
def realizationMap {M N : AbelianMotive.{u}} (f : M ⟶ N) :
    HodgeStructure.Hom M.realization N.realization where
  toLinearMap := N.e.toLinearMap.rangeRestrict ∘ₗ f.hom.toLinearMap ∘ₗ
    (LinearMap.range M.e.toLinearMap).subtype
  map_component pq x hx := by
    have h : (LinearMap.range N.e.toLinearMap).subtype ∘ₗ (N.e.toLinearMap.rangeRestrict ∘ₗ
        f.hom.toLinearMap ∘ₗ (LinearMap.range M.e.toLinearMap).subtype) = N.e.toLinearMap ∘ₗ
          (f.hom.toLinearMap ∘ₗ (LinearMap.range M.e.toLinearMap).subtype) :=
      LinearMap.ext fun _ => rfl
    have hx' := LinearMap.congr_fun (congrArg (LinearMap.baseChange ℂ) h) x
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply] at hx'
    change (LinearMap.range N.e.toLinearMap).subtype.baseChange ℂ _ ∈
      (N.cohomology.hodge.twist N.m).component pq
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, hx']
    exact N.e.map_component (pq + (N.m, N.m)) _ (f.hom.map_component pq _ hx)

end AbelianMotive

/-- For `σ ∈ Aut(ℂ)`, the natural isomorphism `σ : H^n(A, 𝔸_f) → H^n(σA, 𝔸_f)`, through
`H^n(A, 𝔸_f) ≅ Hom_{𝔸_f}(⋀^n V_f A, 𝔸_f)`: precomposition with `⋀^n σ_*⁻¹`, for the
`𝔸_f`-linear `σ_* : V_f A ≃ V_f(σA)` (`P ↦ σP` on torsion points), here any linear isomorphism
`φ : V ≃ W` over any commutative ring `R` (the source's case is `R = 𝔸_f`, `φ = σ_*`).
See more: Clay Math. Proc. 4 (Milne), §14, unnumbered ('Shimura varieties of hodge type'), p. 355.
See more: Milne, *Introduction to Shimura Varieties*, p. 126-127, unnumbered (§ Shimura varieties
of Hodge type).
Catalogue: nt-con-natural-isomorphism-on-a-f-cohomology-of-an-abelian-variety. -/
def LinearEquiv.dualExteriorPowerCongr {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (n : ℕ) (φ : V ≃ₗ[R] W) :
    Module.Dual R (⋀[R]^n V) ≃ₗ[R] Module.Dual R (⋀[R]^n W) :=
  LinearEquiv.dualMap (LinearEquiv.ofLinearMap (exteriorPower.map n φ.symm.toLinearMap)
    (exteriorPower.map n φ.toLinearMap)
    (by rw [← exteriorPower.map_comp, show φ.symm.toLinearMap ∘ₗ φ.toLinearMap = LinearMap.id from
      LinearMap.ext φ.symm_apply_apply, exteriorPower.map_id])
    (by rw [← exteriorPower.map_comp, show φ.toLinearMap ∘ₗ φ.symm.toLinearMap = LinearMap.id from
      LinearMap.ext φ.apply_symm_apply, exteriorPower.map_id]))

variable {RepLG RepGal Mot : Type*} [Category RepLG] [Category RepGal] [Category Mot]
  [MonoidalCategory RepLG] [MonoidalCategory RepGal] [MonoidalCategory Mot] [BraidedCategory RepLG]
  [BraidedCategory RepGal] [BraidedCategory Mot] [Preadditive RepLG] [Preadditive Mot]
  [Linear ℚ RepLG] [Linear ℚ Mot] (infl : RepGal ⥤ RepLG) (artin : RepGal ⥤ Mot) [infl.Braided]
  [artin.Braided]

/-- A pair `(T, κ)`: `T : Rep_ℚ(ᴸG) → Mot(F)` a `ℚ`-linear tensor functor and `κ` a tensor
isomorphism from its restriction to `Rep_ℚ(ᴸG/Ĝ) = Rep_ℚ(Gal(F̃/F))` (along `infl`) to the
functor `artin` onto Artin motives over `F`.
See more: Lafforgue, *Chtoucas pour les groupes réductifs*, §12.2.4, unnumbered, p. 155, prose.
Catalogue: nt-def-motivic-langlands-parameter. -/
structure MotivicLanglandsPair where
  /-- The tensor functor `T`. -/
  T : RepLG ⥤ Mot
  [braided : T.Braided]
  [additive : T.Additive]
  [linear : T.Linear ℚ]
  /-- `κ : T|_{Rep(Gal(F̃/F))} ≅ (Artin motives)`. -/
  κ : infl ⋙ T ≅ artin
  [isMonoidal : NatTrans.IsMonoidal κ.hom]

attribute [instance] MotivicLanglandsPair.braided MotivicLanglandsPair.additive
  MotivicLanglandsPair.linear MotivicLanglandsPair.isMonoidal

/-- A motivic Langlands parameter (granting the standard conjectures): an isomorphism class of
pairs `(T, κ)`, `(T, κ) ≅ (T', κ')` being a tensor isomorphism `α : T ≅ T'` with `κ' ∘ α = κ`.
See more: Lafforgue, *Chtoucas pour les groupes réductifs*, §12.2.4, unnumbered, p. 155, prose.
Catalogue: nt-def-motivic-langlands-parameter. -/
def MotivicLanglandsParameter : Type _ :=
  Quot fun P Q : MotivicLanglandsPair infl artin => ∃ α : P.T ≅ Q.T,
    NatTrans.IsMonoidal α.hom ∧ Functor.isoWhiskerLeft infl α ≪≫ Q.κ = P.κ
