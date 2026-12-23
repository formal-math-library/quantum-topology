import Canon.MatrixFactorization.Equivariant.Merge
import Canon.MatrixFactorization.Equivariant.RegularMapsRep
import Canon.OblomkovRozansky.ReducedSpace

/-!
# The slice of the Knörrer reduction

The points `(X, 1, A, g, Y)` of `𝒳_2` with `X` upper triangular form a slice for the action of `G`
on the points with `X̃_{1--} = 0`.  The slice projects to the reduced space, and the fibre is the
space `𝔫` of the matrices `A`.  Forms on the reduced space whose values are functions on the fibre
correspond to forms on `𝒳_2` that are fixed by `G`, restricted to the slice.  This file shows that
the operators on both correspond.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory

variable {n : ℕ}

/-! ### The strictly upper triangular matrices -/

/-- The space `𝔫` of strictly upper triangular matrices. -/
def strictUpper (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | ∀ i j, j ≤ i → A i j = 0}
  add_mem' hA hB i j h := by simp [hA i j h, hB i j h]
  zero_mem' _ _ _ := rfl
  smul_mem' c A hA i j h := by simp [hA i j h]

/-- The action of `B` on `𝔫` by conjugation. -/
def strictConj (n : ℕ) : Representation ℂ (borelSubgroup n) (strictUpper n) where
  toFun b :=
    { toFun := fun A => ⟨(b : GL (Fin n) ℂ).val * A.1 * ((b : GL (Fin n) ℂ)⁻¹).val,
        conj_strict b A.2⟩
      map_add' := fun A B => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c A => Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun A => Subtype.ext (by simp)
  map_mul' b c := LinearMap.ext fun A => Subtype.ext (by simp [Matrix.mul_assoc])

theorem coe_strictConj (b : borelSubgroup n) (A : strictUpper n) : (strictConj n b A).1 =
    (b : GL (Fin n) ℂ).val * A.1 * ((b : GL (Fin n) ℂ)⁻¹).val :=
  rfl

/-- The action of `B² × T_sc` on `𝔫` by `(b₁, b₂, λ, μ) A = λ² μ² b₁ A b₁⁻¹`. -/
instance : MulAction (EquivGroup Unit n 2) (strictUpper n) where
  smul h A := ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) • strictConj n (h.2.1 0) A
  one_smul A := by
    show ((1 ^ 2 * 1 ^ 2 : ℂˣ) : ℂ) • strictConj n 1 A = A
    simp
  mul_smul g h A := by
    show (((g * h).2.2.1 ^ 2 * (g * h).2.2.2 ^ 2 : ℂˣ) : ℂ) •
        strictConj n (g.2.1 0 * h.2.1 0) A = ((g.2.2.1 ^ 2 * g.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      strictConj n (g.2.1 0) (((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) • strictConj n (h.2.1 0) A)
    rw [map_mul, map_smul, smul_smul, Module.End.mul_apply, ← Units.val_mul]
    congr 2
    simp only [Prod.snd_mul, Prod.fst_mul, mul_pow]
    ac_rfl

theorem coe_smul_strictUpper (h : EquivGroup Unit n 2) (A : strictUpper n) :
    (h • A).1 = ((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      ((h.2.1 0 : GL (Fin n) ℂ).val * A.1 * ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val) :=
  rfl

/-- The polynomials in the entries of a strictly upper triangular matrix. -/
def strictRing (n : ℕ) : Subalgebra ℂ (strictUpper n → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun (p : Fin n × Fin n) A => A.1 p.1 p.2)

theorem entry_mem_strictRing (i j : Fin n) : (fun A => A.1 i j) ∈ strictRing n :=
  Algebra.subset_adjoin ⟨(i, j), rfl⟩

theorem strictRing_smul {a : strictUpper n → ℂ} (ha : a ∈ strictRing n) :
    (fun q : EquivGroup Unit n 2 × strictUpper n => a (q.1 • q.2)) ∈
      prodRing (equivGroupRing unitFunctions n 2) (strictRing n) := by
  set E := equivGroupRing unitFunctions n 2
  have hb : ∀ i j, (fun h : EquivGroup Unit n 2 => (h.2.1 0 : GL (Fin n) ℂ).val i j) ∈ E :=
    fun i j => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, i, j), rfl⟩)))
  have hb' : ∀ i j, (fun h : EquivGroup Unit n 2 => ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val i j) ∈ E :=
    fun i j => inv_mem_equivGroupRing (fun _ _ => Algebra.mem_top) (hb i j)
  have hl : (fun h : EquivGroup Unit n 2 => (h.2.2.1 : ℂ)) ∈ E :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have hm : (fun h : EquivGroup Unit n 2 => (h.2.2.2 : ℂ)) ∈ E :=
    Algebra.subset_adjoin (Or.inr (by simp))
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    convert mul_mem (fst_mem_prodRing (mul_mem (pow_mem hl 2) (pow_mem hm 2))) (matrixMul_mem
      (matrixMul_mem (fun i j => fst_mem_prodRing (hb i j))
        fun i j => snd_mem_prodRing (entry_mem_strictRing i j))
      (fun i j => fst_mem_prodRing (hb' i j)) p.1 p.2) using 1
    funext q
    simp [coe_smul_strictUpper]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The space `𝔫` with the action of `B² × T_sc` by `λ² μ² b₁ A b₁⁻¹`: the fibre of the slice over
the reduced space. -/
def sliceFibre (n : ℕ) : BorelSpace Unit unitFunctions n 2 where
  Point := strictUpper n
  ring := strictRing n
  variety := isCoordinateRing_entries fun i j => j ≤ i
  regular_inv _ _ := Algebra.mem_top
  regular_smul _ := strictRing_smul

/-! ### The slice -/

/-- The point `(X, 1, A, g, Y)` of `𝒳_2` over a point `(X, g, Y)` of the reduced space. -/
def slicePoint (r : (reducedSpace n).Point) (A : (sliceFibre n).Point) :
    (configurationSpace n 2).Point where
  X := r.X
  g := ![1, r.g]
  Y := ![A.1, r.Y]
  Y_strict k i j h := by
    fin_cases k
    · exact A.2 i j h
    · exact r.strictlyUpper i j h

/-- The embedding `(b₁, b₂, λ, μ) ↦ (b₁, b₁, b₂, λ, μ)` of `B² × T_sc` in `G × B² × T_sc`, which
preserves the slice. -/
def sliceHom (n : ℕ) : EquivGroup Unit n 2 →* EquivGroup (GL (Fin n) ℂ) n 2 where
  toFun h := (h.2.1 0, h.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem slicePoint_smul (h : EquivGroup Unit n 2) (r : (reducedSpace n).Point)
    (A : (sliceFibre n).Point) :
    slicePoint (h • r) (h • A) = sliceHom n h • slicePoint r A := by
  refine ConfigPoint.ext rfl (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k
    · show (1 : GL (Fin n) ℂ) = (h.2.1 0 : GL (Fin n) ℂ) * 1 * (h.2.1 0 : GL (Fin n) ℂ)⁻¹
      simp
    · rfl
  · fin_cases k <;> rfl

/-- On the slice the potential is minus the reduced potential. -/
theorem potential_slicePoint (r : (reducedSpace n).Point) (A : (sliceFibre n).Point) :
    potential n (slicePoint r A) = -reducedPotential n r := by
  have h : (r.X * A.1).trace = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases lt_or_ge j i with hji | hij
    · rw [r.upper hji, zero_mul]
    · rw [A.2 j i hij, mul_zero]
  have e : potential n (slicePoint r A) =
      (r.X * ((1 : GL (Fin n) ℂ).val * A.1 * ((1 : GL (Fin n) ℂ)⁻¹).val -
        r.g.val * r.Y * (r.g⁻¹).val)).trace := rfl
  rw [e, reducedPotential, Matrix.mul_sub, Matrix.trace_sub]
  simp [h]

/-- A regular function on `𝒳_2` is regular on the slice. -/
theorem comp_slicePoint_mem {a : (configurationSpace n 2).Point → ℂ}
    (ha : a ∈ (configurationSpace n 2).ring) :
    (fun q : (reducedSpace n).Point × (sliceFibre n).Point => a (slicePoint q.1 q.2)) ∈
      prodRing (reducedSpace n).ring (sliceFibre n).ring := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨⟨k, i, j⟩, rfl⟩
    · exact fst_mem_prodRing (X_mem_reducedRing p.1 p.2)
    · fin_cases k
      · exact Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val i j)
      · exact fst_mem_prodRing (g_mem_reducedRing i j)
    · fin_cases k
      · exact Subalgebra.algebraMap_mem _ (((1 : GL (Fin n) ℂ).val).det)⁻¹
      · exact fst_mem_prodRing detInv_mem_reducedRing
    · fin_cases k
      · exact snd_mem_prodRing (entry_mem_strictRing i j)
      · exact fst_mem_prodRing (Y_mem_reducedRing i j)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem sliceHom_rootSubgroup (a : Root n 2) (t : ℂ) :
    sliceHom n (rootSubgroup a t) =
      rootSubgroup a t * groupIncl ((rootSubgroup (G := Unit) a t).2.1 0 : GL (Fin n) ℂ) :=
  Prod.ext (by simp [sliceHom, rootSubgroup]) (by simp [sliceHom, rootSubgroup])

/-- The restriction of `sliceHom` to the torus. -/
def sliceStrong (n : ℕ) : StrongGroup Unit n 2 →* StrongGroup (GL (Fin n) ℂ) n 2 where
  toFun s := (borelDiag (s.2.1 0), s.2)
  map_one' := Prod.ext (congrArg Subtype.val (map_one borelDiag)) rfl
  map_mul' s t := Prod.ext (congrArg Subtype.val (map_mul borelDiag (s.2.1 0) (t.2.1 0))) rfl

theorem sliceHom_strongIncl (s : StrongGroup Unit n 2) :
    sliceHom n (strongIncl Unit n 2 s) = strongIncl (GL (Fin n) ℂ) n 2 (sliceStrong n s) :=
  rfl

theorem monomialWeight_sliceStrong (T : Finset (Root n 2)) (s : StrongGroup Unit n 2) :
    monomialWeight (GL (Fin n) ℂ) T (sliceStrong n s) = monomialWeight Unit T s := by
  simp only [monomialWeight, MonoidHom.finsetProd_apply]
  rfl

theorem comp_sliceHom_mem {a : EquivGroup (GL (Fin n) ℂ) n 2 → ℂ}
    (ha : a ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n 2) :
    (fun h => a (sliceHom n h)) ∈ equivGroupRing unitFunctions n 2 := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · induction hc using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with ⟨p, rfl⟩ | rfl
        · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, p), rfl⟩)))
        · convert Subalgebra.prod_mem (equivGroupRing unitFunctions n 2)
            (t := Finset.univ) fun (i : Fin n) _ =>
              (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, i), rfl⟩)) :
                (fun h : EquivGroup Unit n 2 => ((h.2.1 0 : GL (Fin n) ℂ).val i i)⁻¹) ∈
                  equivGroupRing unitFunctions n 2) using 1
          funext h
          simp [sliceHom, Matrix.det_of_isUpperTriangular (h.2.1 0).2, Finset.prod_inv_distrib]
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hy with rfl | rfl | rfl | rfl <;> simp [sliceHom]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-! ### Forms on the slice -/

section Forms

variable {W V : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]

/-- The regular maps from the fibre of the slice to a vector space. -/
abbrev fibreMaps (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Submodule ℂ ((sliceFibre n).Point → W) :=
  regularMaps (sliceFibre n).ring W

/-- A form on the reduced space, with values in the maps from the fibre, has the values of a form on
`𝒳_2`. -/
def IsSliceForm (m : Finset (Root n 2) → (reducedSpace n).Point → fibreMaps n W)
    (M : Finset (Root n 2) → (configurationSpace n 2).Point → W) : Prop :=
  ∀ T r A, (m T r).1 A = M T (slicePoint r A)

variable {m m' : Finset (Root n 2) → (reducedSpace n).Point → fibreMaps n W}
  {M : Finset (Root n 2) → (configurationSpace n 2).Point → W}

theorem IsSliceForm.unique (h : IsSliceForm m M) (h' : IsSliceForm m' M) : m = m' :=
  funext fun T => funext fun r => Subtype.ext (funext fun A => (h T r A).trans (h' T r A).symm)

theorem IsSliceForm.ext (h : IsSliceForm m M) (a : Root n 2) :
    IsSliceForm (Forms.ext a m) (Forms.ext a M) := fun T r A => by
  rw [Forms.ext_apply, Forms.ext_apply]
  split_ifs
  · exact congrArg _ (h _ r A)
  · rfl

theorem IsSliceForm.int (h : IsSliceForm m M) (a : Root n 2) :
    IsSliceForm (Forms.int a m) (Forms.int a M) := fun T r A => by
  rw [Forms.int, Forms.int]
  split_ifs
  · rfl
  · exact congrArg _ (h _ r A)

theorem IsSliceForm.sum {α : Type*} (s : Finset α)
    {m : α → Finset (Root n 2) → (reducedSpace n).Point → fibreMaps n W}
    {M : α → Finset (Root n 2) → (configurationSpace n 2).Point → W}
    (h : ∀ i ∈ s, IsSliceForm (m i) (M i)) : IsSliceForm (∑ i ∈ s, m i) (∑ i ∈ s, M i) :=
  fun T r A => by
    simp only [Finset.sum_apply, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i hi => h i hi T r A

theorem IsSliceForm.mem_cochains (h : IsSliceForm m M)
    (hM : M ∈ (configurationSpace n 2).cochains W) :
    m ∈ (reducedSpace n).cochains (fibreMaps n W) :=
  fun T => codRestrict_mem_regularMaps (f := fun r => (m T r).1) (by
    simp only [funext (h T _)]
    exact curry_vec_mem_regularMaps (f := fun q : (reducedSpace n).Point × (sliceFibre n).Point =>
      M T (slicePoint q.1 q.2)) (comp_mem_regularMaps _ (fun _ => comp_slicePoint_mem) (hM T))) _

variable {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) W}
  {ρ' : Representation ℂ (EquivGroup Unit n 2) W}

/-- The Lie algebras of the unipotent radicals act in the same way on both. -/
theorem IsSliceForm.lieForm (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ)
    (hρ' : IsRationalRep unitFunctions ρ')
    (hρρ' : ∀ a t w, ρ' (rootSubgroup a t) w = ρ (sliceHom n (rootSubgroup a t)) w)
    (h : IsSliceForm m M) (hM : M ∈ (configurationSpace n 2).cochains W)
    (hfix : ∀ T g, (configurationSpace n 2).mapRep ρ (groupIncl g) (M T) = M T) (a : Root n 2) :
    IsSliceForm ((reducedSpace n).lieForm (regularMapsRep (sliceFibre n) ρ') a m)
      ((configurationSpace n 2).lieForm ρ a M) := fun T r A => by
  let E : ((reducedSpace n).Point → fibreMaps n W) →ₗ[ℂ] W :=
    { toFun := fun g => (g r).1 A
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h₁ := curveDeriv_linearMap E (curve_mem (isRationalRep_regularMapsRep (sliceFibre n) hρ') a
    (h.mem_cochains hM T))
  have h₂ := curveDeriv_linearMap (LinearMap.proj (slicePoint r A) :
    ((configurationSpace n 2).Point → W) →ₗ[ℂ] W) (curve_mem hρ a (hM T))
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  congr 1
  funext t
  show ρ' (rootSubgroup a t) ((m T ((rootSubgroup a t)⁻¹ • r)).1 ((rootSubgroup a t)⁻¹ • A)) =
    (configurationSpace n 2).mapRep ρ (rootSubgroup a t) (M T) (slicePoint r A)
  rw [h, hρρ', slicePoint_smul, map_inv]
  show (configurationSpace n 2).mapRep ρ (sliceHom n (rootSubgroup a t)) (M T) (slicePoint r A) = _
  rw [sliceHom_rootSubgroup, map_mul, Module.End.mul_apply, hfix]

/-- The Chevalley–Eilenberg differentials correspond. -/
theorem IsSliceForm.ce (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ)
    (hρ' : IsRationalRep unitFunctions ρ')
    (hρρ' : ∀ a t w, ρ' (rootSubgroup a t) w = ρ (sliceHom n (rootSubgroup a t)) w)
    (h : IsSliceForm m M) (hM : M ∈ (configurationSpace n 2).cochains W)
    (hfix : ∀ T g, (configurationSpace n 2).mapRep ρ (groupIncl g) (M T) = M T) :
    IsSliceForm ((reducedSpace n).ce (regularMapsRep (sliceFibre n) ρ') m)
      ((configurationSpace n 2).ce ρ M) :=
  .sum _ fun a _ T r A => congrArg₂ (· - ·)
    (((h.lieForm hρ hρ' hρρ' hM hfix a).ext a) T r A)
    (IsSliceForm.sum _ (fun _ _ => ((h.int a).ext _).ext _) T r A)

/-- A linear map, applied to the values of a map from the fibre. -/
def fibreMap (L : W →ₗ[ℂ] V) : fibreMaps n W →ₗ[ℂ] fibreMaps n V :=
  (L.compLeft _).restrict fun _ => linearMap_comp_mem_regularMaps L

/-- A field of operators on `𝒳_2`, restricted to the slice: at `(X, g, Y)` it acts on the maps from
the fibre by its value at `(X, 1, A, g, Y)`. -/
def sliceField (f : (configurationSpace n 2).Field W V)
    (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps (configurationSpace n 2).ring V) :
    (reducedSpace n).Field (fibreMaps n W) (fibreMaps n V) := fun T r =>
  (LinearMap.pi fun A => (f T (slicePoint r A)).comp (LinearMap.proj A)).restrict fun _ hu =>
    apply_mem_regularMaps (S := sliceFibre n) (fun w => section_vec_mem_regularMaps
      (f := fun q : (reducedSpace n).Point × (sliceFibre n).Point => f T (slicePoint q.1 q.2) w)
      (comp_mem_regularMaps _ (fun _ => comp_slicePoint_mem) (hf T w)) r) hu

theorem sliceField_apply {f : (configurationSpace n 2).Field W V}
    (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps (configurationSpace n 2).ring V)
    (T : Finset (Root n 2)) (r : (reducedSpace n).Point) (u : fibreMaps n W)
    (A : (sliceFibre n).Point) :
    (sliceField f hf T r u).1 A = f T (slicePoint r A) (u.1 A) :=
  rfl

/-- The actions of fields correspond. -/
theorem IsSliceForm.act {σ : W →ₗ[ℂ] W} {τ : V →ₗ[ℂ] V} {ε : ℂ} (hε : ε * ε = 1)
    {f : (configurationSpace n 2).Field W V}
    (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps (configurationSpace n 2).ring V)
    (h : IsSliceForm m M) :
    IsSliceForm ((reducedSpace n).act (fibreMap (ε • σ)) (fibreMap (ε • τ)) (sliceField f hf) m)
      ((configurationSpace n 2).act σ τ f M) := fun T r A => by
  have key : ∀ (k : ℕ) (U : Finset (Root n 2)) (u : fibreMaps n W),
      ((conjParity (fibreMap (ε • σ)) (fibreMap (ε • τ)) ^ k) (sliceField f hf U r) u).1 A =
        (conjParity σ τ ^ k) (f U (slicePoint r A)) (u.1 A) := by
    intro k U
    induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, conjParity_apply,
        conjParity_apply]
      show ε • τ ((_ : fibreMaps n V).1 A) = _
      rw [ih, show (fibreMap (ε • σ) u).1 A = ε • σ (u.1 A) from rfl, map_smul, map_smul,
        smul_smul, hε, one_smul]
  simp only [BorelSpace.act, Forms.mul, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun U _ => ?_
  show Forms.shuffle U (T \ U) • ((_ : fibreMaps n V).1 A) = _
  rw [LinearMap.id_apply, key, h]
  rfl

end Forms

theorem comp_groupIncl_mem {a : EquivGroup (GL (Fin n) ℂ) n 2 → ℂ}
    (ha : a ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n 2) :
    (fun x : ConfigPoint n 2 => a (groupIncl (x.g 0))) ∈ configRing n 2 := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · induction hc using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with ⟨p, rfl⟩ | rfl
        · exact g_mem_configRing 0 p.1 p.2
        · exact detInv_mem_configRing 0
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2)
    · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2 p.2)⁻¹
    · rcases hy with rfl | rfl | rfl | rfl <;> simp [← Pi.one_def]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- A regular map from the fibre extends to a regular map on `𝒳_2` that is fixed by `G`. -/
theorem exists_lift_slicePoint {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) W}
    (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) (u : fibreMaps n W) :
    ∃ f ∈ regularMaps (configurationSpace n 2).ring W,
      (∀ g, (configurationSpace n 2).mapRep ρ (groupIncl g) f = f) ∧
        ∀ r A, f (slicePoint r A) = u.1 A := by
  let fib : (configurationSpace n 2).Point → (sliceFibre n).Point := fun x =>
    ⟨x.Y 0, fun i j h => x.Y_strict 0 i j h⟩
  refine ⟨fun x => ρ (groupIncl (x.g 0)) (u.1 (fib x)),
    apply_mem_regularMaps (S := configurationSpace n 2) (L := fun x => ρ (groupIncl (x.g 0)))
      (fun w => comp_mem_regularMaps (fun x : ConfigPoint n 2 => groupIncl (n := n) (x.g 0))
        (fun _ => comp_groupIncl_mem) (hρ w)) (f := fun x => u.1 (fib x))
      (comp_mem_regularMaps fib (fun a ha => ?_) u.2),
    fun g => funext fun x => ?_, fun r A => ?_⟩
  · induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      exact Y_mem_configRing 0 p.1 p.2
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · have hY : fib ((groupIncl (n := n) g)⁻¹ • x) = fib x := Subtype.ext (by
      refine (smul_Y (groupIncl (n := n) g)⁻¹ x 0).trans ?_
      simp [fib])
    have hg : groupIncl (n := n) g * groupIncl (((groupIncl (n := n) g)⁻¹ • x).g 0) =
        groupIncl (x.g 0) := by
      rw [show ((groupIncl (n := n) g)⁻¹ • x).g 0 = g⁻¹ * x.g 0 * (1 : GL (Fin n) ℂ)⁻¹ from rfl]
      exact Prod.ext (by simp) (by simp)
    rw [mapRep_apply, hY, ← hg, map_mul]
    rfl
  · show ρ (groupIncl (1 : GL (Fin n) ℂ)) (u.1 A) = u.1 A
    rw [show groupIncl (n := n) (1 : GL (Fin n) ℂ) = 1 from rfl, map_one]
    rfl

end FurtherTheory
