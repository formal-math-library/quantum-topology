/-
The Lie algebras of `SL₂`, `GL₂` and of a torus, from their root data.
-/
import Canon.Lemmas.QuantumGroup.ReductiveLieAlgebra
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Lie algebras of `SL₂`, `GL₂` and of a torus

* `lieAlgebra.eq_top_of_lie_mem`: a subspace of the Lie algebra of a root datum that contains
  the generators and is stable under the brackets with them is everything.
* `lieAlgebra.rankOneRep`: for a datum of rank one, the representation on `k²` with weights `x`
  and `x - α`, where `⟨x, α^∨⟩ = 1`.
* `lieAlgebra.sl2Rep`: the Lie algebra of the datum of `SL₂` is mapped isomorphically onto the
  traceless `2 × 2` matrices.
* `lieAlgebra.gl2Rep`: the Lie algebra of the datum of `GL₂` is mapped isomorphically onto all
  `2 × 2` matrices.
* `lieAlgebra.torus_lie`: the Lie algebra of a torus is abelian.
-/

noncomputable section

namespace QuantumGroup

namespace ReductiveDatum

attribute [local instance 100] LieRing.ofAssociativeRing

namespace lieAlgebra

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (k : Type*) [Field k] [CharZero k]

/-- A subspace of the Lie algebra of `G` that contains the generators and is stable under the
brackets with the generators is everything. -/
theorem eq_top_of_lie_mem (S : Submodule k (G.lieAlgebra k)) (hh : ∀ μ, h G k μ ∈ S)
    (he : ∀ i, e G k i ∈ S) (hf : ∀ i, f G k i ∈ S)
    (hhS : ∀ μ, ∀ x ∈ S, ⁅h G k μ, x⁆ ∈ S) (heS : ∀ i, ∀ x ∈ S, ⁅e G k i, x⁆ ∈ S)
    (hfS : ∀ i, ∀ x ∈ S, ⁅f G k i, x⁆ ∈ S) : S = ⊤ := by
  let T : LieSubalgebra k (G.lieAlgebra k) :=
    { carrier := {x | ∀ y ∈ S, ⁅x, y⁆ ∈ S}
      add_mem' := fun {a b} ha hb y hy => by
        rw [add_lie]
        exact S.add_mem (ha y hy) (hb y hy)
      zero_mem' := fun y _ => by
        rw [zero_lie]
        exact S.zero_mem
      smul_mem' := fun c {a} ha y hy => by
        rw [smul_lie]
        exact S.smul_mem c (ha y hy)
      lie_mem' := fun {a b} ha hb y hy => by
        rw [lie_lie]
        exact S.sub_mem (ha _ (hb y hy)) (hb _ (ha y hy)) }
  have hT : ∀ x, x ∈ T := mem_of_generators G k T hhS heS hfS
  let S' : LieSubalgebra k (G.lieAlgebra k) :=
    { S with lie_mem' := fun {a b} _ hb => hT a b hb }
  exact eq_top_iff.2 fun x _ => mem_of_generators G k S' hh he hf x

/-- Stability of a span under a bracket `[g, ·]` may be checked on the spanning set. -/
theorem lie_mem_span {s : Set (G.lieAlgebra k)} {g : G.lieAlgebra k}
    (hs : ∀ x ∈ s, ⁅g, x⁆ ∈ Submodule.span k s) :
    ∀ x ∈ Submodule.span k s, ⁅g, x⁆ ∈ Submodule.span k s := fun x hx => by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero =>
    rw [lie_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [lie_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [lie_smul]
    exact Submodule.smul_mem _ c hx

end General

section RankOne

variable {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (G : ReductiveDatum (Fin 1) Λ) (k : Type*) [Field k] [CharZero k]

/-- The Lie algebra of a datum of rank one is spanned by `e`, `f` and the `h_μ`. -/
theorem span_rankOne :
    Submodule.span k ({e G k 0, f G k 0} ∪ Set.range (h G k)) = ⊤ := by
  have he : e G k 0 ∈ Submodule.span k ({e G k 0, f G k 0} ∪ Set.range (h G k)) :=
    Submodule.subset_span (Or.inl (Or.inl rfl))
  have hf : f G k 0 ∈ Submodule.span k ({e G k 0, f G k 0} ∪ Set.range (h G k)) :=
    Submodule.subset_span (Or.inl (Or.inr rfl))
  have hh : ∀ μ, h G k μ ∈ Submodule.span k ({e G k 0, f G k 0} ∪ Set.range (h G k)) :=
    fun μ => Submodule.subset_span (Or.inr ⟨μ, rfl⟩)
  refine eq_top_of_lie_mem G k _ hh (fun i => Subsingleton.elim 0 i ▸ he)
    (fun i => Subsingleton.elim 0 i ▸ hf) (fun μ => lie_mem_span G k ?_)
    (fun i => lie_mem_span G k ?_) (fun i => lie_mem_span G k ?_)
  · rintro x ((rfl | rfl) | ⟨ν, rfl⟩)
    · rw [lie_h_e]
      exact Submodule.smul_mem _ _ he
    · rw [lie_h_f]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hf)
    · rw [lie_h_h]
      exact Submodule.zero_mem _
  · rw [Subsingleton.elim i 0]
    rintro x ((rfl | rfl) | ⟨ν, rfl⟩)
    · rw [lie_self]
      exact Submodule.zero_mem _
    · rw [lie_e_f]
      exact hh _
    · rw [← lie_skew, lie_h_e]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ he)
  · rw [Subsingleton.elim i 0]
    rintro x ((rfl | rfl) | ⟨ν, rfl⟩)
    · rw [← lie_skew, lie_e_f]
      exact Submodule.neg_mem _ (hh _)
    · rw [lie_self]
      exact Submodule.zero_mem _
    · rw [← lie_skew, lie_h_f, neg_neg]
      exact Submodule.smul_mem _ _ hf

/-- The diagonal matrices `diag(⟨x, μ⟩, ⟨y, μ⟩)`, additive in the coweight `μ`. -/
def diagHom {Λ : Type*} [AddCommGroup Λ] (k : Type*) [Field k] (x y : Λ) :
    (Λ →+ ℤ) →+ Matrix (Fin 2) (Fin 2) k :=
  AddMonoidHom.mk' (fun μ => !![(μ x : k), 0; 0, (μ y : k)]) fun μ ν => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The two-dimensional representation of the Lie algebra of a datum `G` of rank one with
weights `x` and `y = x - α`, where `⟨x, α^∨⟩ = 1`: `h_μ` acts by `diag(⟨x, μ⟩, ⟨y, μ⟩)`, and
`e`, `f` by the elementary matrices `E₁₂`, `E₂₁`. -/
def rankOneRep (x y : Λ) (hxy : x - y = G.root 0) (hx : G.coroot 0 x = 1)
    (hy : G.coroot 0 y = -1) : G.lieAlgebra k →ₗ⁅k⁆ Matrix (Fin 2) (Fin 2) k :=
  lift G (diagHom k x y) (fun _ => !![0, 1; 0, 0]) (fun _ => !![0, 0; 1, 0])
    (fun μ ν => by
      change ⁅!![(μ x : k), 0; 0, (μ y : k)], !![(ν x : k), 0; 0, (ν y : k)]⁆ = 0
      rw [Ring.lie_def]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_comm])
    (fun μ i => by
      change ⁅!![(μ x : k), 0; 0, (μ y : k)], _⁆ = _
      rw [Ring.lie_def, Subsingleton.elim i 0, ← hxy, map_sub]
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    (fun μ i => by
      change ⁅!![(μ x : k), 0; 0, (μ y : k)], _⁆ = _
      rw [Ring.lie_def, Subsingleton.elim i 0, ← hxy, map_sub]
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    (fun i => by
      change _ = !![(G.coroot i x : k), 0; 0, (G.coroot i y : k)]
      rw [Ring.lie_def, Subsingleton.elim i 0, hx, hy]
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)

variable (x y : Λ) (hxy : x - y = G.root 0) (hx : G.coroot 0 x = 1) (hy : G.coroot 0 y = -1)

theorem rankOneRep_h (μ : Λ →+ ℤ) :
    rankOneRep G k x y hxy hx hy (h G k μ) = !![(μ x : k), 0; 0, (μ y : k)] :=
  lift_h _ _ _ _ _ _ _ _ _ _ μ

theorem rankOneRep_e (i : Fin 1) : rankOneRep G k x y hxy hx hy (e G k i) = !![0, 1; 0, 0] :=
  lift_e _ _ _ _ _ _ _ _ _ _ i

theorem rankOneRep_f (i : Fin 1) : rankOneRep G k x y hxy hx hy (f G k i) = !![0, 0; 1, 0] :=
  lift_f _ _ _ _ _ _ _ _ _ _ i

end RankOne

section Sl2

variable (k : Type*) [Field k] [CharZero k]

/-- The defining representation of the Lie algebra of the datum of `SL₂`: `h_μ` acts by
`diag(μ 1, -μ 1)`, and `e`, `f` by the elementary matrices `E₁₂`, `E₂₁`. -/
def sl2Rep : sl2.lieAlgebra k →ₗ⁅k⁆ Matrix (Fin 2) (Fin 2) k :=
  rankOneRep sl2 k 1 (-1) rfl rfl rfl

theorem sl2Rep_h (μ : ℤ →+ ℤ) :
    sl2Rep k (h sl2 k μ) = !![(μ 1 : k), 0; 0, -(μ 1 : k)] := by
  refine (rankOneRep_h sl2 k 1 (-1) rfl rfl rfl μ).trans ?_
  rw [map_neg, Int.cast_neg]

theorem sl2Rep_e (i : Fin 1) : sl2Rep k (e sl2 k i) = !![0, 1; 0, 0] :=
  rankOneRep_e _ _ _ _ _ _ _ i

theorem sl2Rep_f (i : Fin 1) : sl2Rep k (f sl2 k i) = !![0, 0; 1, 0] :=
  rankOneRep_f _ _ _ _ _ _ _ i

/-- In the Lie algebra of the datum of `SL₂`, `h_μ = μ(1) h`, where `h` is the element of the
identity coweight. -/
theorem sl2_h (μ : ℤ →+ ℤ) : h sl2 k μ = (μ 1 : k) • h sl2 k (AddMonoidHom.id ℤ) := by
  rw [← h_zsmul]
  congr 1
  ext
  simp

/-- The Lie algebra of the datum of `SL₂` is spanned by `e`, `f` and `h`. -/
theorem sl2_exists_eq (x : sl2.lieAlgebra k) :
    ∃ a b c : k, a • e sl2 k 0 + b • f sl2 k 0 + c • h sl2 k (AddMonoidHom.id ℤ) = x := by
  rw [← Submodule.mem_span_triple]
  have hx : x ∈ Submodule.span k ({e sl2 k 0, f sl2 k 0} ∪ Set.range (h sl2 k)) := by
    rw [span_rankOne]
    exact Submodule.mem_top
  refine Submodule.span_le.2 ?_ hx
  rintro y ((rfl | rfl) | ⟨ν, rfl⟩)
  · exact Submodule.subset_span (Or.inl rfl)
  · exact Submodule.subset_span (Or.inr (Or.inl rfl))
  · rw [sl2_h k ν]
    have hmem : h sl2 k (AddMonoidHom.id ℤ) ∈ Submodule.span k
        {e sl2 k 0, f sl2 k 0, h sl2 k (AddMonoidHom.id ℤ)} :=
      Submodule.subset_span (Or.inr (Or.inr rfl))
    exact Submodule.smul_mem _ _ hmem

/-- The defining representation of the Lie algebra of the datum of `SL₂` is injective. -/
theorem sl2Rep_injective : Function.Injective (sl2Rep k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, c, rfl⟩ := sl2_exists_eq k x
  rw [map_add, map_add, map_smul, map_smul, map_smul, sl2Rep_e, sl2Rep_f, sl2Rep_h] at hx
  have h01 := congrFun (congrFun hx 0) 1
  have h10 := congrFun (congrFun hx 1) 0
  have h00 := congrFun (congrFun hx 0) 0
  simp at h01 h10 h00
  rw [h01, h10, h00, zero_smul, zero_smul, zero_smul, add_zero, add_zero]

/-- The defining representation of the Lie algebra of the datum of `SL₂` takes its values in the
matrices of trace zero. -/
theorem trace_sl2Rep (x : sl2.lieAlgebra k) : Matrix.trace (sl2Rep k x) = 0 := by
  obtain ⟨a, b, c, rfl⟩ := sl2_exists_eq k x
  rw [map_add, map_add, map_smul, map_smul, map_smul, sl2Rep_e, sl2Rep_f, sl2Rep_h]
  simp [Matrix.trace_fin_two]

end Sl2

section Gl2

variable (k : Type*) [Field k] [CharZero k]

/-- The defining representation of the Lie algebra of the datum of `GL₂`: `h_μ` acts by
`diag(μ (1, 0), μ (0, 1))`, and `e`, `f` by the elementary matrices `E₁₂`, `E₂₁`. -/
def gl2Rep : gl2.lieAlgebra k →ₗ⁅k⁆ Matrix (Fin 2) (Fin 2) k :=
  rankOneRep gl2 k (1, 0) (0, 1) rfl rfl rfl

theorem gl2Rep_h (μ : ℤ × ℤ →+ ℤ) :
    gl2Rep k (h gl2 k μ) = !![(μ (1, 0) : k), 0; 0, (μ (0, 1) : k)] :=
  rankOneRep_h _ _ _ _ _ _ _ μ

theorem gl2Rep_e (i : Fin 1) : gl2Rep k (e gl2 k i) = !![0, 1; 0, 0] :=
  rankOneRep_e _ _ _ _ _ _ _ i

theorem gl2Rep_f (i : Fin 1) : gl2Rep k (f gl2 k i) = !![0, 0; 1, 0] :=
  rankOneRep_f _ _ _ _ _ _ _ i

/-- In the Lie algebra of the datum of `GL₂`, `h_μ = μ(1, 0) h_1 + μ(0, 1) h_2`, where `h_1`
and `h_2` are the elements of the two coordinate coweights. -/
theorem gl2_h (μ : ℤ × ℤ →+ ℤ) :
    h gl2 k μ = (μ (1, 0) : k) • h gl2 k (AddMonoidHom.fst ℤ ℤ) +
      (μ (0, 1) : k) • h gl2 k (AddMonoidHom.snd ℤ ℤ) := by
  rw [← h_zsmul, ← h_zsmul, ← h_add]
  congr 1
  refine AddMonoidHom.ext fun p => ?_
  have hp : p = p.1 • ((1 : ℤ), (0 : ℤ)) + p.2 • ((0 : ℤ), (1 : ℤ)) := by
    ext <;> simp
  rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply,
    AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
  conv_lhs => rw [hp]
  rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_comm (μ (1, 0)), mul_comm (μ (0, 1))]

/-- The Lie algebra of the datum of `GL₂` is spanned by `e`, `f`, `h_1` and `h_2`. -/
theorem gl2_exists_eq (x : gl2.lieAlgebra k) :
    ∃ a b c d : k, a • e gl2 k 0 + b • f gl2 k 0 + (c • h gl2 k (AddMonoidHom.fst ℤ ℤ) +
      d • h gl2 k (AddMonoidHom.snd ℤ ℤ)) = x := by
  have hx : x ∈ Submodule.span k ({e gl2 k 0, f gl2 k 0} ∪ Set.range (h gl2 k)) := by
    rw [span_rankOne]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with (rfl | rfl) | ⟨ν, rfl⟩
    · exact ⟨1, 0, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, 0, by simp⟩
    · exact ⟨0, 0, _, _, by rw [zero_smul, zero_smul, zero_add, zero_add, ← gl2_h]⟩
  | zero => exact ⟨0, 0, 0, 0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, b, c, d, rfl⟩ := hy
    obtain ⟨a', b', c', d', rfl⟩ := hz
    exact ⟨a + a', b + b', c + c', d + d', by simp only [add_smul]; abel⟩
  | smul r y _ hy =>
    obtain ⟨a, b, c, d, rfl⟩ := hy
    exact ⟨r * a, r * b, r * c, r * d, by simp only [smul_add, smul_smul]⟩

/-- The value of the defining representation of `GL₂` on a combination of the generators. -/
theorem gl2Rep_combination (a b c d : k) :
    gl2Rep k (a • e gl2 k 0 + b • f gl2 k 0 + (c • h gl2 k (AddMonoidHom.fst ℤ ℤ) +
      d • h gl2 k (AddMonoidHom.snd ℤ ℤ))) = !![c, a; b, d] := by
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, gl2Rep_e, gl2Rep_f,
    gl2Rep_h, gl2Rep_h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The defining representation of the Lie algebra of the datum of `GL₂` is bijective: that
Lie algebra is the Lie algebra of all `2 × 2` matrices. -/
theorem gl2Rep_bijective : Function.Bijective (gl2Rep k) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, b, c, d, rfl⟩ := gl2_exists_eq k x
    rw [gl2Rep_combination] at hx
    have h01 := congrFun (congrFun hx 0) 1
    have h10 := congrFun (congrFun hx 1) 0
    have h00 := congrFun (congrFun hx 0) 0
    have h11 := congrFun (congrFun hx 1) 1
    simp at h01 h10 h00 h11
    rw [h01, h10, h00, h11]
    simp
  · intro M
    refine ⟨M 0 1 • e gl2 k 0 + M 1 0 • f gl2 k 0 + (M 0 0 • h gl2 k (AddMonoidHom.fst ℤ ℤ) +
      M 1 1 • h gl2 k (AddMonoidHom.snd ℤ ℤ)), ?_⟩
    rw [gl2Rep_combination]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

end Gl2

section Torus

variable (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (k : Type*)
  [Field k] [CharZero k]

/-- In the Lie algebra of a torus every `h_μ` is central. -/
theorem torus_lie_h (μ : Λ →+ ℤ) (z : (torus Λ).lieAlgebra k) : ⁅h (torus Λ) k μ, z⁆ = 0 := by
  have htop : LinearMap.ker (LieAlgebra.ad k ((torus Λ).lieAlgebra k) (h (torus Λ) k μ)) = ⊤ := by
    refine eq_top_of_lie_mem (torus Λ) k _ (fun ν => ?_) (fun i => i.elim0)
      (fun i => i.elim0) (fun ν z hz => ?_) (fun i => i.elim0) (fun i => i.elim0)
    · rw [LinearMap.mem_ker, LieAlgebra.ad_apply, lie_h_h]
    · rw [LinearMap.mem_ker, LieAlgebra.ad_apply] at hz ⊢
      rw [leibniz_lie, lie_h_h, zero_lie, hz, lie_zero, add_zero]
  have hz : z ∈ LinearMap.ker (LieAlgebra.ad k ((torus Λ).lieAlgebra k) (h (torus Λ) k μ)) := by
    rw [htop]
    exact Submodule.mem_top
  exact hz

/-- The Lie algebra of a torus is abelian. -/
theorem torus_lie (x y : (torus Λ).lieAlgebra k) : ⁅x, y⁆ = 0 := by
  let S : Submodule k ((torus Λ).lieAlgebra k) :=
    { carrier := {x : (torus Λ).lieAlgebra k | ∀ z : (torus Λ).lieAlgebra k, ⁅x, z⁆ = 0}
      add_mem' := fun {a b} ha hb z => by rw [add_lie, ha, hb, add_zero]
      zero_mem' := fun z => zero_lie z
      smul_mem' := fun c {a} ha z => by rw [smul_lie, ha, smul_zero] }
  have htop : S = ⊤ := by
    refine eq_top_of_lie_mem (torus Λ) k S (fun μ => torus_lie_h Λ k μ) (fun i => i.elim0)
      (fun i => i.elim0) (fun μ x _ z => ?_) (fun i => i.elim0) (fun i => i.elim0)
    rw [torus_lie_h, zero_lie]
  have hx : x ∈ S := by
    rw [htop]
    exact Submodule.mem_top
  exact hx y

end Torus

end lieAlgebra

end ReductiveDatum

end QuantumGroup

end
