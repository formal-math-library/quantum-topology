import Canon.Lemmas.QuantumGroup.Triangular.Relations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Bilinear

/-!
# A module realising the triangular decomposition

Let `D` be a Serre datum and `P` a `k`-algebra with elements `eP i` satisfying the Serre
relations.  On `L →₀ P` the `eP i` act by twisted left multiplication and `L` by translation;
this is a Borel module (`borel`).  On the induced module `List I →₀ N` of a Borel module `N`
all relations hold except the Serre relations between the lowering operators (`serre_eOp`).
The quotient `IndMod` by the smallest submodule containing the images of the lowering Serre
operators and stable under the lowering operators is stable under all operators, and carries
a representation of all relations (`isRep_indMod`); `TriMod` is the case `N = L →₀ P`
(`isRep_triMod`).
-/

noncomputable section

namespace QuantumGroup.Triangular

variable {k I L : Type*} [CommRing k] [AddCommGroup L]

section Intertwine

variable {M M' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M']

/-- A linear map intertwining `x` with `x'` and `z` with `z'` intertwines their iterated
twisted commutators. -/
theorem twAd_intertwine (π : M →ₗ[k] M') {x z : Module.End k M} {x' z' : Module.End k M'}
    (hx : ∀ m, π (x m) = x' (π m)) (hz : ∀ m, π (z m) = z' (π m)) (ts : List k) (m : M) :
    π (twAd x ts z m) = twAd x' ts z' (π m) := by
  induction ts generalizing m with
  | nil => exact hz m
  | cons t ts ih =>
    simp only [twAd_cons, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
      map_sub, map_smul, hx, ih]

/-- Relations other than the Serre relations pass to a quotient: if a surjective linear map
intertwines the operators `e`, `f`, `g` with `e'`, `f'`, `g'`, the latter satisfy the
relations when the former do. -/
theorem IsPreRep.of_surjective {D : Datum k I L} (π : M →ₗ[k] M') (hπ : Function.Surjective π)
    {e f : I → Module.End k M} {g : L → Module.End k M}
    {e' f' : I → Module.End k M'} {g' : L → Module.End k M'}
    (he : ∀ i m, π (e i m) = e' i (π m)) (hf : ∀ i m, π (f i m) = f' i (π m))
    (hg : ∀ μ m, π (g μ m) = g' μ (π m)) (h : IsPreRep D e f g) : IsPreRep D e' f' g' where
  g_zero := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨m, rfl⟩ := hπ y
    rw [← hg, h.g_zero]; rfl
  g_add μ ν := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨m, rfl⟩ := hπ y
    rw [Module.End.mul_apply, ← hg, ← hg, ← hg, h.g_add]; rfl
  g_e μ i := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨m, rfl⟩ := hπ y
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, ← he, ← hg, ← hg,
      ← he, ← map_smul, ← Module.End.mul_apply, h.g_e]; rfl
  g_f μ i := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨m, rfl⟩ := hπ y
    rw [Module.End.mul_apply, LinearMap.smul_apply, Module.End.mul_apply, ← hf, ← hg, ← hg,
      ← hf, ← map_smul, ← Module.End.mul_apply, h.g_f]; rfl
  e_f i := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨m, rfl⟩ := hπ y
    rw [Module.End.mul_apply, LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, ← hf, ← he, ← he, ← hf, ← hg, ← hg, ← map_sub, ← map_smul,
      ← map_add, ← Module.End.mul_apply, h.e_f]; rfl
  e_f_ne i j hij := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨m, rfl⟩ := hπ y
    rw [Module.End.mul_apply, Module.End.mul_apply, ← hf, ← he, ← he, ← hf,
      ← Module.End.mul_apply, h.e_f_ne i j hij]; rfl

end Intertwine

section Borel

variable (D : Datum k I L) {P : Type*} [Ring P] [Algebra k P] (eP : I → P)

/-- The Borel module `L →₀ P` of an algebra `P` with elements `eP i`: the lattice acts by
translation and `e i` by left multiplication with `eP i`, twisted by the character. -/
def borel : D.BorelModule (L →₀ P) where
  e i := Finsupp.lsum k fun ν => Finsupp.lsingle ν ∘ₗ (D.χ i (-ν) • Algebra.lmul k P (eP i))
  g μ := Finsupp.lmapDomain P k fun ν => μ + ν
  g_zero := by
    refine Finsupp.lhom_ext' fun ν => LinearMap.ext fun x => ?_
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  g_add μ ν := by
    refine Finsupp.lhom_ext' fun ρ => LinearMap.ext fun x => ?_
    simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, add_assoc]
  g_e μ i := by
    refine Finsupp.lhom_ext' fun ν => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lsum_single,
      LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.smul_single, smul_smul]
    congr 2
    rw [neg_add, D.χ_add, ← mul_assoc, D.χ_mul_neg, one_mul]

@[simp] theorem borel_e_single (i : I) (ν : L) (x : P) :
    (borel D eP).e i (Finsupp.single ν x) = Finsupp.single ν (D.χ i (-ν) • (eP i * x)) := by
  simp [borel]

@[simp] theorem borel_g_single (μ ν : L) (x : P) :
    (borel D eP).g μ (Finsupp.single ν x) = Finsupp.single (μ + ν) x := by
  simp [borel, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

end Borel

section Serre

variable (D : SerreDatum k I L)

/-- If the Serre relations hold in `P`, they hold for the operators `e i` of the Borel module
`L →₀ P`. -/
theorem serre_borel {P : Type*} [Ring P] [Algebra k P] (eP : I → P) {i j : I}
    (hP : D.serre i j (eP i) (eP j) = 0) :
    D.serre i j ((borel D.toDatum eP).e i) ((borel D.toDatum eP).e j) = 0 := by
  refine Finsupp.lhom_ext' fun ν => LinearMap.ext fun x => ?_
  have key := twAd_intertwine (k := k) (Finsupp.lsingle ν : P →ₗ[k] L →₀ P)
    (x := D.χ i (-ν) • Algebra.lmul k P (eP i)) (z := D.χ j (-ν) • Algebra.lmul k P (eP j))
    (x' := (borel D.toDatum eP).e i) (z' := (borel D.toDatum eP).e j)
    (fun m => by simp) (fun m => by simp)
    (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) x
  have h0 : twAd (Algebra.lmul k P (eP i)) (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j))
      (Algebra.lmul k P (eP j)) = 0 := by
    rw [← map_twAd]
    have : twAd (eP i) (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) (eP j) = 0 := hP
    rw [this, map_zero]
  rw [twAd_smul_smul, h0, smul_zero] at key
  simpa [SerreDatum.serre] using key.symm

variable [DecidableEq I] {N : Type*} [AddCommGroup N] [Module k N]
  (B : D.toDatum.BorelModule N)

/-- If the Serre relation for `(i, j)` holds for the operators `e` of a Borel module, it holds
for the raising operators of its induced module. -/
theorem serre_eOp {i j : I} (hij : i ≠ j) (hB : D.serre i j (B.e i) (B.e j) = 0) :
    D.serre i j (eOp D.toDatum B i) (eOp D.toDatum B j) = 0 := by
  have pre := isPreRep_induced D.toDatum B
  refine Finsupp.lhom_ext' fun w => LinearMap.ext fun n => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  induction w with
  | nil =>
    have key := twAd_intertwine (k := k) (Finsupp.lsingle [] : N →ₗ[k] List I →₀ N)
      (x := B.e i) (z := B.e j) (x' := eOp D.toDatum B i) (z' := eOp D.toDatum B j)
      (fun m => by simp) (fun m => by simp)
      (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) n
    have hB' : twAd (B.e i) (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) (B.e j) = 0 :=
      hB
    rw [hB'] at key
    simpa [SerreDatum.serre] using key.symm
  | cons l w ih =>
    have h := LinearMap.congr_fun (pre.serre_e_mul_f (D := D) hij l) (Finsupp.single w n)
    rw [Module.End.mul_apply, Module.End.mul_apply, fOp_single, ih, map_zero] at h
    exact h

end Serre

section Quotient

variable (D : SerreDatum k I L) (N : Type*) [AddCommGroup N] [Module k N]

/-- The Serre submodule of the induced module: the span of the images of the lowering Serre
operators under all words in the lowering operators. -/
def serreSub : Submodule k (List I →₀ N) :=
  Submodule.span k {x | ∃ i j, i ≠ j ∧ ∃ (w : List I) (y : List I →₀ N),
    x = (w.map (fOp k N)).prod (D.serre i j (fOp k N i) (fOp k N j) y)}

variable {N}

theorem serreSub_gen_mem {i j : I} (hij : i ≠ j) (w : List I) (y : List I →₀ N) :
    (w.map (fOp k N)).prod (D.serre i j (fOp k N i) (fOp k N j) y) ∈ serreSub D N :=
  Submodule.subset_span ⟨i, j, hij, w, y, rfl⟩

/-- The Serre submodule is stable under the lowering operators. -/
theorem fOp_mem_serreSub (l : I) {x : List I →₀ N} (hx : x ∈ serreSub D N) :
    fOp k N l x ∈ serreSub D N := by
  have : serreSub D N ≤ (serreSub D N).comap (fOp k N l) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, hij, w, y, rfl⟩
    exact serreSub_gen_mem D hij (l :: w) y
  exact this hx

variable [DecidableEq I] (B : D.toDatum.BorelModule N)

/-- The Serre submodule is stable under the group-like operators. -/
theorem gOp_mem_serreSub (μ : L) {x : List I →₀ N} (hx : x ∈ serreSub D N) :
    gOp D.toDatum B μ x ∈ serreSub D N := by
  have pre := isPreRep_induced D.toDatum B
  have : serreSub D N ≤ (serreSub D N).comap (gOp D.toDatum B μ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, hij, w, y, rfl⟩
    have h1 := LinearMap.congr_fun (pre.g_mul_prod_f μ w)
      (D.serre i j (fOp k N i) (fOp k N j) y)
    have h2 := LinearMap.congr_fun (pre.g_mul_serre_f (D := D) μ i j) y
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at h1 h2
    show gOp D.toDatum B μ _ ∈ serreSub D N
    rw [h1, h2, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (serreSub_gen_mem D hij w _))
  exact this hx

/-- The Serre submodule is stable under the raising operators. -/
theorem eOp_mem_serreSub (l : I) {x : List I →₀ N} (hx : x ∈ serreSub D N) :
    eOp D.toDatum B l x ∈ serreSub D N := by
  have pre := isPreRep_induced D.toDatum B
  have : serreSub D N ≤ (serreSub D N).comap (eOp D.toDatum B l) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, hij, w, y, rfl⟩
    show eOp D.toDatum B l _ ∈ serreSub D N
    induction w with
    | nil =>
      have h := LinearMap.congr_fun (pre.serre_f_mul_e (D := D) hij l) y
      simp only [Module.End.mul_apply] at h
      simp only [List.map_nil, List.prod_nil, Module.End.one_apply]
      rw [← h]
      exact serreSub_gen_mem D hij [] _
    | cons l' w ih =>
      have h := LinearMap.congr_fun (eOp_fOp D.toDatum B l l')
        ((w.map (fOp k N)).prod (D.serre i j (fOp k N i) (fOp k N j) y))
      simp only [LinearMap.comp_apply, LinearMap.add_apply] at h
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rw [h]
      refine Submodule.add_mem _ (fOp_mem_serreSub D l' ih) ?_
      split_ifs
      · simp only [LinearMap.smul_apply, LinearMap.sub_apply]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (gOp_mem_serreSub D B _ (serreSub_gen_mem D hij w y))
          (gOp_mem_serreSub D B _ (serreSub_gen_mem D hij w y)))
      · simp
  exact this hx

end Quotient

section IndMod

variable (D : SerreDatum k I L) (N : Type*) [AddCommGroup N] [Module k N]

/-- The induced module of a Borel module modulo its Serre submodule. -/
abbrev IndMod : Type _ := (List I →₀ N) ⧸ serreSub D N

/-- The lowering operators on `IndMod`. -/
def indF (j : I) : Module.End k (IndMod D N) :=
  Submodule.mapQ _ _ (fOp k N j) fun _ hx => fOp_mem_serreSub D j hx

/-- The lowering operator on the class of an element. -/
@[simp] theorem indF_mk (j : I) (x : List I →₀ N) :
    indF D N j (Submodule.Quotient.mk x) = Submodule.Quotient.mk (fOp k N j x) := rfl

variable {N} [DecidableEq I] (B : D.toDatum.BorelModule N)

/-- The group-like operators on `IndMod`. -/
def indK (μ : L) : Module.End k (IndMod D N) :=
  Submodule.mapQ _ _ (gOp D.toDatum B μ) fun _ hx => gOp_mem_serreSub D B μ hx

/-- The raising operators on `IndMod`. -/
def indE (i : I) : Module.End k (IndMod D N) :=
  Submodule.mapQ _ _ (eOp D.toDatum B i) fun _ hx => eOp_mem_serreSub D B i hx

/-- The group-like operator on the class of an element. -/
@[simp] theorem indK_mk (μ : L) (x : List I →₀ N) :
    indK D B μ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (gOp D.toDatum B μ x) := rfl

/-- The raising operator on the class of an element. -/
@[simp] theorem indE_mk (i : I) (x : List I →₀ N) :
    indE D B i (Submodule.Quotient.mk x) = Submodule.Quotient.mk (eOp D.toDatum B i x) := rfl

/-- If the Serre relations hold for the raising operators of the Borel module, the operators
on `IndMod` satisfy all relations. -/
theorem isRep_indMod (hB : ∀ i j, i ≠ j → D.serre i j (B.e i) (B.e j) = 0) :
    IsRep D (indE D B) (indF D N) (indK D B) where
  toIsPreRep := IsPreRep.of_surjective (serreSub D N).mkQ
    (Submodule.mkQ_surjective _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (isPreRep_induced D.toDatum B)
  serre_e i j hij := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    have key := twAd_intertwine (k := k) (serreSub D N).mkQ
      (x := eOp D.toDatum B i) (z := eOp D.toDatum B j)
      (x' := indE D B i) (z' := indE D B j) (fun _ => rfl) (fun _ => rfl)
      (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) m
    have h0 := serre_eOp D B hij (hB i j hij)
    have h0' : twAd (eOp D.toDatum B i)
        (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j))
        (eOp D.toDatum B j) = 0 := h0
    rw [h0'] at key
    simpa [SerreDatum.serre] using key.symm
  serre_f i j hij := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    have key := twAd_intertwine (k := k) (serreSub D N).mkQ
      (x := fOp k N i) (z := fOp k N j)
      (x' := indF D N i) (z' := indF D N j) (fun _ => rfl) (fun _ => rfl)
      (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) m
    have hmem : twAd (fOp k N i) (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j))
        (fOp k N j) m ∈ serreSub D N := by
      have := serreSub_gen_mem D hij [] m
      simpa [SerreDatum.serre] using this
    have hz : (serreSub D N).mkQ (twAd (fOp k N i)
        (serreTwists (D.χ j (D.α i)) (D.χ i (D.α i)) (D.n i j)) (fOp k N j) m) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hmem
    rw [hz] at key
    simpa [SerreDatum.serre] using key.symm

end IndMod

section TriMod

variable (D : SerreDatum k I L) (P : Type*) [Ring P] [Algebra k P]

/-- The induced module of the Borel module `L →₀ P` modulo its Serre submodule. -/
abbrev TriMod : Type _ := IndMod D (L →₀ P)

variable {P} [DecidableEq I] (eP : I → P)

/-- If the Serre relations hold in `P`, the operators on `TriMod` satisfy all relations. -/
theorem isRep_triMod (hP : ∀ i j, i ≠ j → D.serre i j (eP i) (eP j) = 0) :
    IsRep D (indE D (borel D.toDatum eP)) (indF D (L →₀ P)) (indK D (borel D.toDatum eP)) :=
  isRep_indMod D (borel D.toDatum eP) fun i j hij => serre_borel D eP (hP i j hij)

end TriMod

end QuantumGroup.Triangular

end
