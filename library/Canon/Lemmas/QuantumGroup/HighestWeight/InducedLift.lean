/-
The universal property of the induced modules of the triangular decomposition.
-/
import Canon.Lemmas.QuantumGroup.Triangular.Quotient

/-!
# Maps out of induced modules

Let `D` be a Serre datum, `N` a Borel module and `IndMod D N` its induced module modulo the
Serre relations.  Let `V` be a module with operators `e i`, `f i`, `g μ` satisfying the
relations of `D` other than the Serre relations for the `e i`.  A linear map `t : N → V` that
intertwines the operators of the Borel module with the `e i` and the `g μ` extends to a linear
map `indLift : IndMod D N → V`, which sends the class of the word `w` with coefficient `n` to
`f_w (t n)` and intertwines all operators (`indLift_indF`, `indLift_indK`, `indLift_indE`).

We also record the coefficient of the empty word as a linear map `IndMod D N → N`
(`vacCoeff`).
-/

noncomputable section

namespace QuantumGroup.Triangular

variable {k I L : Type*} [CommRing k] [AddCommGroup L]

section LiftT

variable {N : Type*} [AddCommGroup N] [Module k N] {V : Type*} [AddCommGroup V] [Module k V]
  (f : I → Module.End k V) (t : N →ₗ[k] V)

/-- The linear map from the space of words with coefficients in `N` to `V` that sends the word
`w` with coefficient `n` to `f_w (t n)`. -/
def indLiftT : (List I →₀ N) →ₗ[k] V :=
  Finsupp.lsum k fun w => (w.map f).prod ∘ₗ t

/-- The value of `indLiftT` on a word with a single coefficient. -/
@[simp] theorem indLiftT_single (w : List I) (n : N) :
    indLiftT f t (Finsupp.single w n) = (w.map f).prod (t n) := by
  rw [indLiftT, Finsupp.lsum_single]
  rfl

/-- `indLiftT` intertwines the lowering operator `fOp j` with `f j`. -/
theorem indLiftT_fOp (j : I) (x : List I →₀ N) :
    indLiftT f t (fOp k N j x) = f j (indLiftT f t x) := by
  have : indLiftT f t ∘ₗ fOp k N j = f j ∘ₗ indLiftT f t := by
    refine Finsupp.lhom_ext' fun w => LinearMap.ext fun n => ?_
    simp
  exact LinearMap.congr_fun this x

variable (D : SerreDatum k I L) {f}

/-- `indLiftT` kills the Serre submodule when the `f i` satisfy the Serre relations. -/
theorem serreSub_le_ker_indLiftT (hf : ∀ i j, i ≠ j → D.serre i j (f i) (f j) = 0) :
    serreSub D N ≤ LinearMap.ker (indLiftT f t) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, j, hij, w, y, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Module.End.one_apply]
    have key := twAd_intertwine (k := k) (indLiftT f t)
      (x := fOp k N i) (z := fOp k N j) (x' := f i) (z' := f j)
      (indLiftT_fOp f t i) (indLiftT_fOp f t j)
      (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) y
    have h0 : twAd (f i) (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) (f j) = 0 :=
      hf i j hij
    rw [h0, LinearMap.zero_apply] at key
    exact key
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [indLiftT_fOp, ih, map_zero]

variable {e : I → Module.End k V} {g : L → Module.End k V} (B : D.toDatum.BorelModule N)
  (hV : IsPreRep D.toDatum e f g)

include hV in
/-- `indLiftT` intertwines the group-like operator `gOp μ` with `g μ`. -/
theorem indLiftT_gOp (hg : ∀ μ n, g μ (t n) = t (B.g μ n)) (μ : L) (x : List I →₀ N) :
    indLiftT f t (gOp D.toDatum B μ x) = g μ (indLiftT f t x) := by
  have : indLiftT f t ∘ₗ gOp D.toDatum B μ = g μ ∘ₗ indLiftT f t := by
    refine Finsupp.lhom_ext' fun w => LinearMap.ext fun n => ?_
    have h := LinearMap.congr_fun (hV.g_mul_prod_f μ w) (t n)
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at h
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, gOp_single, indLiftT_single,
      map_smul]
    rw [h, hg]
  exact LinearMap.congr_fun this x

variable [DecidableEq I]

include hV in
/-- `indLiftT` intertwines the raising operator `eOp i` with `e i`. -/
theorem indLiftT_eOp (he : ∀ i n, e i (t n) = t (B.e i n))
    (hg : ∀ μ n, g μ (t n) = t (B.g μ n)) (i : I) (x : List I →₀ N) :
    indLiftT f t (eOp D.toDatum B i x) = e i (indLiftT f t x) := by
  have : indLiftT f t ∘ₗ eOp D.toDatum B i = e i ∘ₗ indLiftT f t := by
    refine Finsupp.lhom_ext' fun w => ?_
    induction w with
    | nil =>
      refine LinearMap.ext fun n => ?_
      simp [he]
    | cons j w ih =>
      refine LinearMap.ext fun n => ?_
      have ih' := LinearMap.congr_fun ih n
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply] at ih' ⊢
      have e1 : (Finsupp.single (j :: w) n : List I →₀ N)
          = fOp k N j (Finsupp.single w n) := by simp
      rw [eOp_single_cons, map_add, indLiftT_fOp, ih', e1, indLiftT_fOp]
      split_ifs with h
      · subst h
        have hs : indLiftT f t
            (gOp D.toDatum B (D.α i) (Finsupp.single w n)
              - gOp D.toDatum B (-D.α i) (Finsupp.single w n))
            = g (D.α i) (indLiftT f t (Finsupp.single w n))
              - g (-D.α i) (indLiftT f t (Finsupp.single w n)) := by
          rw [← indLiftT_gOp t D B hV hg, ← indLiftT_gOp t D B hV hg]
          exact (indLiftT f t).map_sub
            (gOp D.toDatum B (D.α i) (Finsupp.single w n))
            (gOp D.toDatum B (-D.α i) (Finsupp.single w n))
        have hef := LinearMap.congr_fun (hV.e_f i) (indLiftT f t (Finsupp.single w n))
        simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.sub_apply] at hef
        rw [map_smul, hs, hef]
      · have hef := LinearMap.congr_fun (hV.e_f_ne i j h) (indLiftT f t (Finsupp.single w n))
        simp only [Module.End.mul_apply] at hef
        rw [map_zero, add_zero, hef]
  exact LinearMap.congr_fun this x

end LiftT

section Lift

variable {N : Type*} [AddCommGroup N] [Module k N] {V : Type*} [AddCommGroup V] [Module k V]
  (D : SerreDatum k I L) {e f : I → Module.End k V} {g : L → Module.End k V}
  (t : N →ₗ[k] V) (hf : ∀ i j, i ≠ j → D.serre i j (f i) (f j) = 0)

/-- The linear map from the induced module `IndMod D N` to `V` that sends the class of the word
`w` with coefficient `n` to `f_w (t n)`. -/
def indLift : IndMod D N →ₗ[k] V :=
  (serreSub D N).liftQ (indLiftT f t) (serreSub_le_ker_indLiftT t D hf)

/-- `indLift` on the class of an element is `indLiftT`. -/
@[simp] theorem indLift_mk (x : List I →₀ N) :
    indLift D t hf (Submodule.Quotient.mk x) = indLiftT f t x := rfl

/-- `indLift` intertwines the lowering operators. -/
theorem indLift_indF (j : I) (m : IndMod D N) :
    indLift D t hf (indF D N j m) = f j (indLift D t hf m) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [indF_mk, indLift_mk, indLift_mk, indLiftT_fOp]

variable [DecidableEq I] (B : D.toDatum.BorelModule N) (hV : IsPreRep D.toDatum e f g)
  (hg : ∀ μ n, g μ (t n) = t (B.g μ n))

include hV hg in
/-- `indLift` intertwines the group-like operators. -/
theorem indLift_indK (μ : L) (m : IndMod D N) :
    indLift D t hf (indK D B μ m) = g μ (indLift D t hf m) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [indK_mk, indLift_mk, indLift_mk, indLiftT_gOp t D B hV hg]

include hV hg in
/-- `indLift` intertwines the raising operators. -/
theorem indLift_indE (he : ∀ i n, e i (t n) = t (B.e i n)) (i : I) (m : IndMod D N) :
    indLift D t hf (indE D B i m) = e i (indLift D t hf m) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [indE_mk, indLift_mk, indLift_mk, indLiftT_eOp t D B hV he hg]

end Lift

section VacCoeff

variable (D : SerreDatum k I L) (N : Type*) [AddCommGroup N] [Module k N]

/-- The coefficient of the empty word vanishes on the image of a Serre operator. -/
theorem twAd_fOp_apply_nil (i j : I) (ts : List k) (y : List I →₀ N) :
    (twAd (fOp k N i) ts (fOp k N j) y) [] = 0 := by
  have hf : ∀ (l : I) (x : List I →₀ N), (fOp k N l x) [] = 0 := by
    intro l x
    rw [fOp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨w, hw⟩
    exact List.cons_ne_nil l w hw
  induction ts generalizing y with
  | nil => exact hf j y
  | cons t ts ih =>
    simp only [twAd_cons, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, hf, ih, smul_zero, sub_zero]

/-- The coefficient of the empty word, as a linear map on the induced module. -/
def vacCoeff : IndMod D N →ₗ[k] N :=
  (serreSub D N).liftQ (Finsupp.lapply []) <| by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, hij, w, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lapply_apply]
    cases w with
    | nil => exact twAd_fOp_apply_nil N i j _ y
    | cons l w =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rw [fOp, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨w', hw'⟩
      exact List.cons_ne_nil l w' hw'

/-- The coefficient of the empty word of the class of an element. -/
@[simp] theorem vacCoeff_mk (x : List I →₀ N) :
    vacCoeff D N (Submodule.Quotient.mk x) = x [] := rfl

end VacCoeff

end QuantumGroup.Triangular

end
