import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic

open TensorProduct

namespace Soergel.Internal

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
variable {W : Type*} [AddCommGroup W] [Module k W]
variable {ι : Type*} [DecidableEq ι]

/-- A family of submodules whose supremum is everything and which admits, for every index, a
linear endomorphism fixing that submodule pointwise and killing all the others, is an internal
direct sum decomposition. -/
theorem isInternal_of_proj (P : ι → Submodule k V) (hsup : ⨆ i, P i = ⊤)
    (π : ι → V →ₗ[k] V) (h1 : ∀ i, ∀ v ∈ P i, π i v = v)
    (h2 : ∀ i j, i ≠ j → ∀ v ∈ P j, π i v = 0) : DirectSum.IsInternal P := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ hsup
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro v hv hv'
  have hker : (⨆ j, ⨆ (_ : j ≠ i), P j) ≤ LinearMap.ker (π i) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro w hw
    exact h2 i j (Ne.symm hj) w hw
  have := hker hv'
  rw [LinearMap.mem_ker, h1 i v hv] at this
  exact this

/-- The projection of an internal direct sum onto one of its pieces, as an endomorphism. -/
noncomputable def proj (P : ι → Submodule k V) (h : DirectSum.IsInternal P) (i : ι) : V →ₗ[k] V :=
  (P i).subtype ∘ₗ DirectSum.component k ι (fun i => P i) i ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap P) h).symm.toLinearMap

theorem proj_mem (P : ι → Submodule k V) (h : DirectSum.IsInternal P) (i : ι) (v : V) :
    proj P h i v ∈ P i := by
  simp [proj]

theorem proj_of_mem (P : ι → Submodule k V) (h : DirectSum.IsInternal P) {i : ι} {v : V}
    (hv : v ∈ P i) : proj P h i v = v := by
  simp only [proj, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Submodule.coe_subtype]
  rw [← DirectSum.apply_eq_component, h.ofBijective_coeLinearMap_of_mem hv]

theorem proj_of_mem_ne (P : ι → Submodule k V) (h : DirectSum.IsInternal P) {i j : ι}
    (hij : i ≠ j) {v : V} (hv : v ∈ P j) : proj P h i v = 0 := by
  simp only [proj, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Submodule.coe_subtype]
  rw [← DirectSum.apply_eq_component, h.ofBijective_coeLinearMap_of_mem_ne (Ne.symm hij) hv]
  rfl



/-- The image of an internal direct sum decomposition under a surjective linear map whose kernel
is preserved by the projections is an internal direct sum decomposition of the target. -/
theorem isInternal_map (P : ι → Submodule k V) (h : DirectSum.IsInternal P) (f : V →ₗ[k] W)
    (hf : Function.Surjective f)
    (hker : ∀ i, ∀ v ∈ LinearMap.ker f, proj P h i v ∈ LinearMap.ker f) :
    DirectSum.IsInternal (fun i => (P i).map f) := by
  have key : ∀ i, ∃ π' : W →ₗ[k] W, ∀ v, π' (f v) = f (proj P h i v) := by
    intro i
    let e := f.quotKerEquivOfSurjective hf
    refine ⟨e.toLinearMap ∘ₗ (LinearMap.ker f).mapQ (LinearMap.ker f) (proj P h i)
      (fun v hv => hker i v hv) ∘ₗ e.symm.toLinearMap, ?_⟩
    intro v
    have hv : e.symm (f v) = Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hv,
      Submodule.mapQ_apply]
    rfl
  choose π' hπ' using key
  refine isInternal_of_proj _ ?_ π' ?_ ?_
  · rw [← Submodule.map_iSup, h.submodule_iSup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]
  · rintro i _ ⟨v, hv, rfl⟩
    rw [hπ', proj_of_mem P h hv]
  · rintro i j hij _ ⟨v, hv, rfl⟩
    rw [hπ', proj_of_mem_ne P h hij hv, map_zero]

/-- Variant of `isInternal_map`: it suffices that the kernel is spanned by elements each of which
lies in one of the pieces. -/
theorem isInternal_map_of_span (P : ι → Submodule k V) (h : DirectSum.IsInternal P)
    (f : V →ₗ[k] W) (hf : Function.Surjective f) (S : Set V)
    (hS : LinearMap.ker f = Submodule.span k S) (hhom : ∀ s ∈ S, ∃ i, s ∈ P i) :
    DirectSum.IsInternal (fun i => (P i).map f) := by
  refine isInternal_map P h f hf ?_
  intro i v hv
  rw [hS] at hv ⊢
  induction hv using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨j, hj⟩ := hhom s hs
    by_cases hij : i = j
    · subst hij
      rw [proj_of_mem P h hj]
      exact Submodule.subset_span hs
    · rw [proj_of_mem_ne P h hij hj]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- The product of two internal direct sum decompositions indexed by the same type. -/
theorem isInternal_prod (P : ι → Submodule k V) (Q : ι → Submodule k W)
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) :
    DirectSum.IsInternal (fun i => (P i).prod (Q i)) := by
  refine isInternal_of_proj _ ?_ (fun i => (proj P hP i).prodMap (proj Q hQ i)) ?_ ?_
  · rw [eq_top_iff]
    rintro ⟨v, w⟩ -
    have hv : v ∈ ⨆ i, P i := by rw [hP.submodule_iSup_eq_top]; trivial
    have hw : w ∈ ⨆ i, Q i := by rw [hQ.submodule_iSup_eq_top]; trivial
    have h1 : ((v, 0) : V × W) ∈ ⨆ i, (P i).prod (Q i) := by
      induction hv using Submodule.iSup_induction' with
      | mem i x hx =>
        exact Submodule.mem_iSup_of_mem i ⟨hx, zero_mem _⟩
      | zero => exact zero_mem _
      | add x y _ _ hx hy =>
        have : ((x + y, 0) : V × W) = (x, 0) + (y, 0) := by simp
        rw [this]; exact add_mem hx hy
    have h2 : ((0, w) : V × W) ∈ ⨆ i, (P i).prod (Q i) := by
      induction hw using Submodule.iSup_induction' with
      | mem i x hx =>
        exact Submodule.mem_iSup_of_mem i ⟨zero_mem _, hx⟩
      | zero => exact zero_mem _
      | add x y _ _ hx hy =>
        have : ((0, x + y) : V × W) = (0, x) + (0, y) := by simp
        rw [this]; exact add_mem hx hy
    have : ((v, w) : V × W) = (v, 0) + (0, w) := by simp
    rw [this]; exact add_mem h1 h2
  · rintro i ⟨v, w⟩ ⟨hv, hw⟩
    simp only [LinearMap.prodMap_apply, Prod.mk.injEq]
    exact ⟨proj_of_mem P hP hv, proj_of_mem Q hQ hw⟩
  · rintro i j hij ⟨v, w⟩ ⟨hv, hw⟩
    simp only [LinearMap.prodMap_apply, Prod.mk_eq_zero]
    exact ⟨proj_of_mem_ne P hP hij hv, proj_of_mem_ne Q hQ hij hw⟩

/-- Reindexing an internal direct sum decomposition along a bijection of index types. -/
theorem isInternal_comp_equiv {κ : Type*} [DecidableEq κ] (P : ι → Submodule k V)
    (h : DirectSum.IsInternal P) (e : κ ≃ ι) : DirectSum.IsInternal (fun j => P (e j)) := by
  refine isInternal_of_proj _ ?_ (fun j => proj P h (e j)) ?_ ?_
  · rw [e.iSup_comp (g := P), h.submodule_iSup_eq_top]
  · intro j v hv
    exact proj_of_mem P h hv
  · intro i j hij v hv
    exact proj_of_mem_ne P h (fun heq => hij (e.injective heq)) hv

/-- Extending an internal direct sum decomposition indexed by `κ` to the index type `κ × κ'`
by placing it in the slice with second coordinate `b₀` and zero elsewhere. -/
theorem isInternal_slice {κ κ' : Type*} [DecidableEq κ] [DecidableEq κ']
    (P : κ → Submodule k V) (h : DirectSum.IsInternal P) (b₀ : κ') :
    DirectSum.IsInternal (fun p : κ × κ' => if p.2 = b₀ then P p.1 else ⊥) := by
  refine isInternal_of_proj _ ?_ (fun p => if p.2 = b₀ then proj P h p.1 else 0) ?_ ?_
  · rw [eq_top_iff, ← h.submodule_iSup_eq_top]
    refine iSup_le fun a => ?_
    refine le_trans ?_ (le_iSup _ (a, b₀))
    simp
  · rintro ⟨a, b⟩ v hv
    by_cases hb : b = b₀
    · simp only [hb, if_true] at hv ⊢
      exact proj_of_mem P h hv
    · simp only [hb, if_false, Submodule.mem_bot] at hv ⊢
      simp [hv]
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hne v hv
    by_cases hb' : b' = b₀
    · simp only [hb', if_true] at hv
      by_cases hb : b = b₀
      · simp only [hb, if_true]
        refine proj_of_mem_ne P h ?_ hv
        rintro rfl
        exact hne (by rw [hb, hb'])
      · simp [hb]
    · simp only [hb', if_false, Submodule.mem_bot] at hv
      simp [hv]

/-- The endomorphism of an internally graded module acting on the `i`-th piece as multiplication
by the scalar `c i`. -/
noncomputable def scale (P : ι → Submodule k V) (h : DirectSum.IsInternal P) (c : ι → k) :
    V →ₗ[k] V :=
  DirectSum.toModule k ι V (fun i => c i • (P i).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap P) h).symm.toLinearMap

theorem scale_of_mem (P : ι → Submodule k V) (h : DirectSum.IsInternal P) (c : ι → k) {i : ι}
    {v : V} (hv : v ∈ P i) : scale P h c v = c i • v := by
  have hsymm : (LinearEquiv.ofBijective (DirectSum.coeLinearMap P) h).symm v =
      DirectSum.lof k ι (fun i => P i) i ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    change v = DirectSum.coeLinearMap P _
    rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  simp only [scale, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hsymm,
    DirectSum.toModule_lof]
  rfl

/-- Two linear maps that agree on every piece of an internal direct sum decomposition are
equal. -/
theorem ext_of_isInternal (P : ι → Submodule k V) (h : DirectSum.IsInternal P)
    {f g : V →ₗ[k] W} (hfg : ∀ i, ∀ v ∈ P i, f v = g v) : f = g := by
  have hle : (⨆ j, P j) ≤ LinearMap.eqLocus f g := iSup_le fun j v hv => hfg j v hv
  rw [h.submodule_iSup_eq_top] at hle
  ext v
  exact hle (Submodule.mem_top : v ∈ ⊤)

/-- Induction principle: a property of the elements of an internally graded module that holds
for zero, for homogeneous elements and is preserved by sums holds for all elements. -/
theorem induction_of_isInternal (P : ι → Submodule k V) (h : DirectSum.IsInternal P)
    {motive : V → Prop} (zero : motive 0) (mem : ∀ i, ∀ v ∈ P i, motive v)
    (add : ∀ v w, motive v → motive w → motive (v + w)) (v : V) : motive v := by
  have hv : v ∈ ⨆ i, P i := by rw [h.submodule_iSup_eq_top]; trivial
  induction hv using Submodule.iSup_induction' with
  | mem i x hx => exact mem i x hx
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

/-- A linear endomorphism that preserves every piece of an internal direct sum decomposition
commutes with the projections. -/
theorem proj_comm (P : ι → Submodule k V) (h : DirectSum.IsInternal P) (T : V →ₗ[k] V)
    (hT : ∀ i, ∀ v ∈ P i, T v ∈ P i) (i : ι) (v : V) : proj P h i (T v) = T (proj P h i v) := by
  have : proj P h i ∘ₗ T = T ∘ₗ proj P h i := by
    refine ext_of_isInternal P h ?_
    intro j w hw
    simp only [LinearMap.coe_comp, Function.comp_apply]
    by_cases hij : i = j
    · subst hij
      rw [proj_of_mem P h (hT i w hw), proj_of_mem P h hw]
    · rw [proj_of_mem_ne P h hij (hT j w hw), proj_of_mem_ne P h hij hw, map_zero]
  exact LinearMap.congr_fun this v

/-- Every element of an internally graded module is the sum of finitely many of its
projections. -/
theorem exists_finset_sum_proj (P : ι → Submodule k V) (h : DirectSum.IsInternal P) (v : V) :
    ∃ s : Finset ι, v = ∑ i ∈ s, proj P h i v := by
  classical
  refine induction_of_isInternal P h
    (motive := fun v => ∃ s : Finset ι, v = ∑ i ∈ s, proj P h i v) ?_ ?_ ?_ v
  · exact ⟨∅, by simp⟩
  · intro i v hv
    exact ⟨{i}, by simp [proj_of_mem P h hv]⟩
  · rintro v w ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, ?_⟩
    have hv : ∀ j ∈ s ∪ t, j ∉ s → proj P h j v = 0 := by
      intro j _ hj
      rw [hs, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      exact proj_of_mem_ne P h (fun hji : j = i => hj (hji ▸ hi)) (proj_mem P h i v)
    have hw : ∀ j ∈ s ∪ t, j ∉ t → proj P h j w = 0 := by
      intro j _ hj
      rw [ht, map_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      exact proj_of_mem_ne P h (fun hji : j = i => hj (hji ▸ hi)) (proj_mem P h i w)
    simp only [map_add, Finset.sum_add_distrib]
    rw [← Finset.sum_subset Finset.subset_union_left hv,
      ← Finset.sum_subset Finset.subset_union_right hw, ← hs, ← ht]

section Tensor

variable {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The piece of total degree `c` of a tensor product of two graded modules: the span of the
pure tensors of homogeneous elements whose degrees add up to `c`. -/
def tensorPiece (P : G → Submodule k M) (Q : G → Submodule k N) (c : G) :
    Submodule k (M ⊗[k] N) :=
  Submodule.span k {t | ∃ p m n, m ∈ P p ∧ n ∈ Q (c - p) ∧ m ⊗ₜ[k] n = t}

/-- The candidate projection onto the piece of total degree `c` of a tensor product. -/
noncomputable def tensorProj (P : G → Submodule k M) (Q : G → Submodule k N)
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) (c : G) :
    M ⊗[k] N →ₗ[k] M ⊗[k] N :=
  TensorProduct.lift
    ((DirectSum.toModule k G (N →ₗ[k] M ⊗[k] N)
        (fun p => (LinearMap.lcomp k (M ⊗[k] N) (proj Q hQ (c - p))) ∘ₗ
          (TensorProduct.mk k M N) ∘ₗ (P p).subtype)) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hP).symm.toLinearMap)

theorem tensorProj_tmul (P : G → Submodule k M) (Q : G → Submodule k N)
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) (c : G) {p : G} {m : M}
    (hm : m ∈ P p) (n : N) :
    tensorProj P Q hP hQ c (m ⊗ₜ[k] n) = m ⊗ₜ[k] proj Q hQ (c - p) n := by
  have hsymm : (LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hP).symm m =
      DirectSum.lof k G (fun i => P i) p ⟨m, hm⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    change m = DirectSum.coeLinearMap P _
    rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  simp only [tensorProj, TensorProduct.lift.tmul, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, hsymm, DirectSum.toModule_lof]
  rfl

theorem tensorProj_of_mem (P : G → Submodule k M) (Q : G → Submodule k N)
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) (c : G) :
    ∀ v ∈ tensorPiece P Q c, tensorProj P Q hP hQ c v = v := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, m, n, hm, hn, rfl⟩ := ht
    rw [tensorProj_tmul P Q hP hQ c hm, proj_of_mem Q hQ hn]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, hx]

theorem tensorProj_of_mem_ne (P : G → Submodule k M) (Q : G → Submodule k N)
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) {c c' : G} (hc : c ≠ c') :
    ∀ v ∈ tensorPiece P Q c', tensorProj P Q hP hQ c v = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨p, m, n, hm, hn, rfl⟩ := ht
    rw [tensorProj_tmul P Q hP hQ c hm, proj_of_mem_ne Q hQ ?_ hn, tmul_zero]
    intro h
    exact hc (sub_left_injective h)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

theorem tmul_mem_iSup_tensorPiece (P : G → Submodule k M) (Q : G → Submodule k N)
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) (m : M) (n : N) :
    m ⊗ₜ[k] n ∈ ⨆ c, tensorPiece P Q c := by
  have hm : m ∈ ⨆ i, P i := by rw [hP.submodule_iSup_eq_top]; trivial
  have hn : n ∈ ⨆ i, Q i := by rw [hQ.submodule_iSup_eq_top]; trivial
  induction hm using Submodule.iSup_induction' with
  | mem p m hm =>
    induction hn using Submodule.iSup_induction' with
    | mem q n hn =>
      refine Submodule.mem_iSup_of_mem (p + q) (Submodule.subset_span ⟨p, m, n, hm, ?_, rfl⟩)
      simpa using hn
    | zero => simp
    | add n n' _ _ h h' => rw [tmul_add]; exact add_mem h h'
  | zero => simp
  | add m m' _ _ h h' => rw [add_tmul]; exact add_mem h h'

/-- The total-degree pieces of the tensor product of two internally graded modules form an
internal direct sum decomposition. -/
theorem isInternal_tensorPiece (P : G → Submodule k M) (Q : G → Submodule k N)
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) :
    DirectSum.IsInternal (tensorPiece P Q) := by
  refine isInternal_of_proj _ ?_ (tensorProj P Q hP hQ) (tensorProj_of_mem P Q hP hQ)
    (fun c c' hc => tensorProj_of_mem_ne P Q hP hQ hc)
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨m, n, rfl⟩
  exact tmul_mem_iSup_tensorPiece P Q hP hQ m n

end Tensor

end Soergel.Internal
