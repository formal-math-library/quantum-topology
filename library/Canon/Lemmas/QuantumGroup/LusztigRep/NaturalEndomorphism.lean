/-
Endomorphisms of the objects of `Rep_q(G)` that commute with all morphisms.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.FractionKernel
import Canon.Lemmas.QuantumGroup.LusztigRep.LocallyFinite
import Canon.Lemmas.QuantumGroup.RestrictedChevalley
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations

/-!
# Endomorphisms that commute with all morphisms

A family of endomorphisms of the objects of finite rank of `Rep_q(G)` over a field that commutes
with all morphisms comes from the quantum group: on every object it is a sum of products of divided
powers of the `E_i`, a projection on a graded piece and divided powers of the `F_i`.  For the
endomorphisms of an object are an object as well, and these sums are a subobject that contains the
identity.

## Main definitions

* `QuantumGroup.LusztigRep.triangularSpan`: the sums of these products.
* `QuantumGroup.LusztigRep.regular`: the algebra of endomorphisms as an object.

## Main results

* `QuantumGroup.RestrictedUq.F_mul_E`: the commutation formula with the `F_i` on the left.
* `QuantumGroup.FreeLusztigRep.mem_triangularSpan_of_natural`
-/

universe u

open CategoryTheory

noncomputable section

namespace QuantumGroup

/-- The commutation formula with the divided powers of `F_i` on the left. -/
theorem RestrictedUq.F_mul_E {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
    (R : LatticeDatum C Λ) (B : Type*) [CommRing B] (ζ : Bˣ) (i : I) (r s : ℕ) :
    RestrictedUq.F R B ζ i r * RestrictedUq.E R B ζ i s =
      ∑ t ∈ Finset.range (min r s + 1), (-1 : ℤ) ^ t • (RestrictedUq.E R B ζ i (s - t) *
        RestrictedUq.kBinomial R B ζ i (r + s - t - 1) t * RestrictedUq.F R B ζ i (r - t)) := by
  have h := congrArg (RestrictedUq.chevalley R B ζ) (RestrictedUq.E_mul_F R B ζ i r s)
  simp only [map_mul, map_sum, RestrictedUq.chevalley_E, RestrictedUq.chevalley_F,
    RestrictedUq.chevalley_kBinomial] at h
  rw [h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 4
  ring

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

namespace LusztigRep

/-- The span of the products of divided powers of the `E_i`, a projection on a graded piece and
divided powers of the `F_i`. -/
def triangularSpan (V : LusztigRep G k q) : Submodule k (Module.End k V.V) :=
  Submodule.span k {f | ∃ (v w : List (I × ℕ)) (x : Λ),
    V.ρ (v.map fun p => RestrictedUq.E _ k q p.1 p.2).prod * V.proj x *
      V.ρ (w.map fun p => RestrictedUq.F _ k q p.1 p.2).prod = f}

variable {V : LusztigRep G k q} {f : Module.End k V.V}

/-- The span is stable under products with the divided powers of the `E_i`. -/
theorem rho_E_mul_mem_triangularSpan (hf : f ∈ V.triangularSpan) (i : I) (r : ℕ) :
    V.ρ (RestrictedUq.E _ k q i r) * f ∈ V.triangularSpan := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, w, x, rfl⟩ := hf
    refine Submodule.subset_span ⟨(i, r) :: v, w, x, ?_⟩
    rw [List.map_cons, List.prod_cons, map_mul, mul_assoc, mul_assoc, mul_assoc]
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact add_mem hf hg
  | smul c f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hf

/-- The span is stable under products with the projections on the graded pieces. -/
theorem proj_mul_mem_triangularSpan (hf : f ∈ V.triangularSpan) (x : Λ) :
    V.proj x * f ∈ V.triangularSpan := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, w, y, rfl⟩ := hf
    induction v generalizing x with
    | nil =>
      rw [List.map_nil, List.prod_nil, map_one, one_mul, ← mul_assoc]
      obtain rfl | h := eq_or_ne x y
      · refine Submodule.subset_span ⟨[], w, x, ?_⟩
        rw [List.map_nil, List.prod_nil, map_one, one_mul]
        congr 1
        exact (V.proj_comp_proj x).symm
      · have h0 : V.proj x * V.proj y = 0 :=
          LinearMap.ext fun v => V.proj_of_mem_of_ne (V.proj_mem y v) h.symm
        rw [h0, zero_mul]
        exact zero_mem _
    | cons p v hv =>
      have h : V.proj x * V.ρ (RestrictedUq.E _ k q p.1 p.2) =
          V.ρ (RestrictedUq.E _ k q p.1 p.2) * V.proj (x - p.2 • G.root p.1) := by
        have h := V.proj_comp_rho_E p.1 p.2 (x - p.2 • G.root p.1)
        rwa [sub_add_cancel] at h
      have := rho_E_mul_mem_triangularSpan (hv (x - p.2 • G.root p.1)) p.1 p.2
      rw [List.map_cons, List.prod_cons, map_mul]
      simpa only [← mul_assoc, h] using this
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact add_mem hf hg
  | smul c f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hf

variable [Module.Finite k V.V]

/-- The span is stable under products with endomorphisms that act on the graded pieces by
scalars. -/
theorem mul_mem_triangularSpan_of_apply_eq {a : Module.End k V.V} {c : Λ → k}
    (ha : ∀ x, ∀ v ∈ V.weight x, a v = c x • v) (hf : f ∈ V.triangularSpan) :
    a * f ∈ V.triangularSpan := by
  obtain ⟨S, hS⟩ := V.exists_finset_weight
  have h : a = ∑ x ∈ S, c x • V.proj x := by
    conv_lhs => rw [← mul_one a, Module.End.one_eq_id, ← V.sum_proj hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => LinearMap.ext fun v => ha x _ (V.proj_mem x v)
  rw [h, Finset.sum_mul]
  refine sum_mem fun x _ => ?_
  rw [smul_mul_assoc]
  exact Submodule.smul_mem _ _ (proj_mul_mem_triangularSpan hf x)

/-- The span is stable under products with the divided powers of the `F_i`. -/
theorem rho_F_mul_mem_triangularSpan (hf : f ∈ V.triangularSpan) (i : I) (r : ℕ) :
    V.ρ (RestrictedUq.F _ k q i r) * f ∈ V.triangularSpan := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, w, y, rfl⟩ := hf
    induction v generalizing i r with
    | nil =>
      rw [List.map_nil, List.prod_nil, map_one, one_mul, ← mul_assoc]
      refine Submodule.subset_span ⟨[], (i, r) :: w, y - r • G.root i, ?_⟩
      rw [List.map_nil, List.prod_nil, map_one, one_mul, List.map_cons, List.prod_cons, map_mul,
        ← mul_assoc]
      exact congrArg (· * _) (V.proj_comp_rho_F i r y)
    | cons p v hv =>
      rw [List.map_cons, List.prod_cons, map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul]
      obtain ⟨j, s⟩ := p
      obtain rfl | h := eq_or_ne i j
      · rw [RestrictedUq.F_mul_E, map_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine sum_mem fun t _ => ?_
        have := zsmul_mem (rho_E_mul_mem_triangularSpan (mul_mem_triangularSpan_of_apply_eq
          (V.kBinomial_apply i (r + s - t - 1) t) (hv i (r - t))) i (s - t)) ((-1) ^ t)
        simpa only [map_zsmul, map_mul, smul_mul_assoc, ← mul_assoc] using this
      · rw [← (RestrictedUq.commute_E_F _ k q h.symm s r).eq, map_mul]
        have := rho_E_mul_mem_triangularSpan (hv i r) j s
        simpa only [← mul_assoc] using this
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact add_mem hf hg
  | smul c f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hf

/-- The span is a left ideal of the image of the quantum group. -/
theorem rho_mul_mem_triangularSpan (hf : f ∈ V.triangularSpan)
    (a : RestrictedUq G.latticeDatum k q) : V.ρ a * f ∈ V.triangularSpan := by
  have ha : a ∈ Algebra.adjoin k _ :=
    (RestrictedUq.adjoin_generators G.latticeDatum k q).symm ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction generalizing f with
  | mem b hb =>
    obtain (⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩ := hb
    · exact rho_E_mul_mem_triangularSpan hf i n
    · exact rho_F_mul_mem_triangularSpan hf i n
    · exact mul_mem_triangularSpan_of_apply_eq (V.K_apply μ) hf
  | algebraMap r =>
    rw [AlgHom.commutes, ← Algebra.smul_def]
    exact Submodule.smul_mem _ r hf
  | add b c _ _ hb hc =>
    rw [map_add, add_mul]
    exact add_mem (hb hf) (hc hf)
  | mul b c _ _ hb hc =>
    rw [map_mul, mul_assoc]
    exact hb (hc hf)

variable (V) in
/-- The algebra of endomorphisms of an object as an object, with the action from the left. -/
def regular : LusztigRep G k q where
  V := Module.End k V.V
  ρ := (Algebra.lmul k (Module.End k V.V)).comp V.ρ
  weight x := Submodule.compatibleMaps ⊤ (V.weight x)
  iSupIndep_weight x := Submodule.disjoint_def.2 fun f hf hf' => by
    have h : (⨆ (y) (_ : y ≠ x), Submodule.compatibleMaps ⊤ (V.weight y)) ≤
        LinearMap.ker (LinearMap.mulLeft k (V.proj x)) := iSup₂_le fun y hy f hf =>
      LinearMap.ext fun v => V.proj_of_mem_of_ne (hf Submodule.mem_top) hy
    exact LinearMap.ext fun v => (V.proj_of_mem (hf Submodule.mem_top)).symm.trans
      (LinearMap.congr_fun (h hf') v)
  iSup_weight := eq_top_iff.2 fun f _ => by
    obtain ⟨S, hS⟩ := V.exists_finset_weight
    have h : f = ∑ x ∈ S, V.proj x * f := by
      rw [← Finset.sum_mul, V.sum_proj hS]
      rfl
    rw [h]
    exact sum_mem fun x _ => Submodule.mem_iSup_of_mem x fun v _ => V.proj_mem x (f v)
  K_apply μ x f hf := LinearMap.ext fun v => V.K_apply μ x (f v) (hf Submodule.mem_top)
  kBinomial_apply i c t x f hf :=
    LinearMap.ext fun v => V.kBinomial_apply i c t x (f v) (hf Submodule.mem_top)
  E_mem i r x f hf v _ := V.E_mem i r x (f v) (hf Submodule.mem_top)
  F_mem i r x f hf v _ := V.F_mem i r x (f v) (hf Submodule.mem_top)
  finite_E i f := (V.finite_rho_E i).subset fun r hr h => hr (by simp [h])
  finite_F i f := (V.finite_rho_F i).subset fun r hr h => hr (by simp [h])

/-- The projection on a graded piece of the endomorphisms. -/
theorem proj_regular (x : Λ) (f : Module.End k V.V) : V.regular.proj x f = V.proj x * f := by
  refine LinearMap.congr_fun (g := LinearMap.mulLeft k (V.proj x))
    (V.regular.linearMap_ext fun y f hf => ?_) f
  obtain rfl | h := eq_or_ne y x
  · exact (V.regular.proj_of_mem hf).trans
      (LinearMap.ext fun v => (V.proj_of_mem (hf Submodule.mem_top)).symm)
  · exact (V.regular.proj_of_mem_of_ne hf h).trans
      (LinearMap.ext fun v => (V.proj_of_mem_of_ne (hf Submodule.mem_top) h).symm)

end LusztigRep

/-- **Endomorphisms that commute with all morphisms** are sums of products of divided powers of the
`E_i`, projections on graded pieces and divided powers of the `F_i`. -/
theorem FreeLusztigRep.mem_triangularSpan_of_natural
    {z : ∀ V : FreeLusztigRep G k q, Module.End k V.obj.V}
    (hz : ∀ ⦃V W : FreeLusztigRep G k q⦄ (f : V ⟶ W), f.hom.1 ∘ₗ z V = z W ∘ₗ f.hom.1)
    (V : FreeLusztigRep G k q) : z V ∈ V.obj.triangularSpan := by
  have h1 : 1 ∈ V.obj.triangularSpan := by
    obtain ⟨S, hS⟩ := V.obj.exists_finset_weight
    rw [Module.End.one_eq_id, ← V.obj.sum_proj hS]
    exact sum_mem fun x _ => Submodule.subset_span ⟨[], [], x, by simp⟩
  let M : FreeLusztigRep G k q := ⟨V.obj.regular.restrict V.obj.triangularSpan
    (fun a f hf => LusztigRep.rho_mul_mem_triangularSpan hf a) fun x f hf =>
      (congrArg (· ∈ V.obj.triangularSpan) (LusztigRep.proj_regular x f)).mpr
        (LusztigRep.proj_mul_mem_triangularSpan hf x),
    inferInstanceAs (Module.Finite k V.obj.triangularSpan),
    inferInstanceAs (Module.Free k V.obj.triangularSpan)⟩
  let e (v : V.obj.V) : M ⟶ V := ObjectProperty.homMk
    ⟨LinearMap.applyₗ v ∘ₗ V.obj.triangularSpan.subtype, fun _ => rfl,
      fun x f hf => hf Submodule.mem_top⟩
  let f : V.obj.triangularSpan := ⟨1, h1⟩
  let g : V.obj.triangularSpan := z M f
  have h : z V = g := LinearMap.ext fun v => (LinearMap.congr_fun (hz (e v)) f).symm
  exact h ▸ g.2

end QuantumGroup
