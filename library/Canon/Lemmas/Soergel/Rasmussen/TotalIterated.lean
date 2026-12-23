import Canon.Lemmas.Soergel.Rasmussen.Total
import Canon.Lemmas.Soergel.Rasmussen.Components
import Canon.Lemmas.Homology.Iterated
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The total homology of a complex of bimodules as an iterated homology

For a complex `M` of graded bimodules the homology `totalHomology N s b` of the complex of the
cohomologies of `dKR N` is built from graded pieces: cycles and boundaries of `dKR N` inside the
chains of a fixed degree. The chains are the direct sum of the pieces `totalPiece N s b` and
`dKR N` is homogeneous of degree `N + 1`, so a chain of one piece that is a boundary is the
boundary of a chain of one piece. Hence `totalHomology N s b` is the iterated homology of the
pair of endomorphisms `dKR N`, `vertSigned` of the module of all chains at the pieces of
homological degrees `b - 1` and `b`, in which the boundaries of `dKR N` are taken in the whole
module.

## Main results

* `Soergel.BimoduleComplex.totalProj`: the projection of the chains onto `totalPiece N s b`.
* `Soergel.BimoduleComplex.dKR_totalProj`: `dKR N` carries the component of degree `s` of a
  chain to the component of degree `s + (N + 1)` of its image.
* `Soergel.BimoduleComplex.nonempty_iterHomology_linearEquiv_totalHomology`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (N : ℕ)

/-- The component of a Koszul chain of degree `s`, for the grading in which `dKR N` has degree
`N + 1`, and of homological degree `b`: the value at a set of `c` variables is projected to the
part of internal degree `s + (N - 1) c` and homological degree `b`. -/
def totalProj (s b : ℤ) : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  LinearMap.pi fun I =>
    M.pieceProj (s + ((N : ℤ) - 1) * (I.card : ℤ)) b ∘ₗ LinearMap.proj I

theorem totalProj_apply (s b : ℤ) (f : Finset (Fin n) → M.carrier) (I : Finset (Fin n)) :
    M.totalProj N s b f I = M.pieceProj (s + ((N : ℤ) - 1) * (I.card : ℤ)) b (f I) :=
  rfl

theorem totalProj_mem (s b : ℤ) (f : Finset (Fin n) → M.carrier) :
    M.totalProj N s b f ∈ M.totalPiece N s b :=
  fun I => M.pieceProj_mem _ b (f I)

theorem totalProj_of_mem {s b : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.totalPiece N s b) : M.totalProj N s b f = f :=
  funext fun I => M.pieceProj_of_mem (hf I)

/-- The Koszul differential of Hochschild homology carries the component of degree `s` of a
chain to the component of degree `s + (N + 1)` of its image. -/
theorem hochschildDiff_totalProj (s b : ℤ) (f : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (M.totalProj N s b f) =
      M.totalProj N (s + (N + 1)) b (M.hochschildDiff f) := by
  funext J
  rw [totalProj_apply, hochschildDiff_eq, koszulDiff_apply', koszulDiff_apply', map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc : ((insert i J).card : ℤ) = (J.card : ℤ) + 1 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
    push_cast
    ring
  have h := M.pieceProj_map (M.theta i) 2 0 (fun p b m hm => by
    simpa using M.theta_mem i hm) (s + ((N : ℤ) - 1) * ((insert i J).card : ℤ)) b
    (f (insert i J))
  rw [add_zero, hc, show s + ((N : ℤ) - 1) * ((J.card : ℤ) + 1) + 2 =
    s + ((N : ℤ) + 1) + ((N : ℤ) - 1) * (J.card : ℤ) by ring] at h
  rw [totalProj_apply, map_zsmul, hc, h]

/-- The exterior multiplication by the operators `π_i` carries the component of degree `s` of
a chain to the component of degree `s + (N + 1)` of its image. -/
theorem dMinus_totalProj (s b : ℤ) (f : Finset (Fin n) → M.carrier) :
    M.dMinus N (M.totalProj N s b f) = M.totalProj N (s + (N + 1)) b (M.dMinus N f) := by
  funext I
  rw [totalProj_apply, dMinus_apply, dMinus_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hc : ((I.erase i).card : ℤ) = (I.card : ℤ) - 1 := by
    rw [Finset.card_erase_of_mem hi]
    have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have h := M.pieceProj_map (M.arcOp N i) (2 * (N : ℤ)) 0 (fun p b m hm => by
    simpa using M.arcOp_mem N i hm) (s + ((N : ℤ) - 1) * ((I.erase i).card : ℤ)) b
    (f (I.erase i))
  rw [add_zero, hc, show s + ((N : ℤ) - 1) * ((I.card : ℤ) - 1) + 2 * (N : ℤ) =
    s + ((N : ℤ) + 1) + ((N : ℤ) - 1) * (I.card : ℤ) by ring] at h
  rw [totalProj_apply, map_zsmul, hc, h]

/-- The operator `dKR N` carries the component of degree `s` of a chain to the component of
degree `s + (N + 1)` of its image. -/
theorem dKR_totalProj (s b : ℤ) (f : Finset (Fin n) → M.carrier) :
    M.dKR N (M.totalProj N s b f) = M.totalProj N (s + (N + 1)) b (M.dKR N f) := by
  simp only [dKR, LinearMap.add_apply, map_add]
  rw [M.hochschildDiff_totalProj, M.dMinus_totalProj]

/-- A chain of degree `s` and homological degree `b` that is a boundary of `dKR N` is the
boundary of a chain of degree `s - (N + 1)` and homological degree `b`. -/
theorem mem_totalBoundaries_of_mem_range {s b : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.totalPiece N s b) (hr : f ∈ LinearMap.range (M.dKR N)) :
    f ∈ M.totalBoundaries N s b := by
  obtain ⟨g, rfl⟩ := hr
  refine ⟨M.totalProj N (s - (N + 1)) b g, M.totalProj_mem N _ b g, ?_⟩
  rw [M.dKR_totalProj, sub_add_cancel, M.totalProj_of_mem N hf]

/-- The homology of the complex of the cohomologies of `dKR N` on the terms of a complex of
bimodules is the iterated homology of `dKR N` and of the signed differential on the module of
all Koszul chains, at the pieces of degree `s` and homological degrees `b - 1` and `b`. -/
theorem nonempty_iterHomology_linearEquiv_totalHomology (s b : ℤ) :
    Nonempty (iterHomology (M.dKR N) M.vertSigned (M.totalPiece N s (b - 1))
      (M.totalPiece N s b) ≃ₗ[k] M.totalHomology N s b) := by
  -- the cycles of the iterated homology are cycles of `dKR N` of the piece
  have hcyc : ∀ z ∈ iterCycles (M.dKR N) M.vertSigned (M.totalPiece N s b),
      z ∈ M.totalCycles N s b := fun z hz =>
    ⟨(mem_iterCycles.1 hz).1, LinearMap.mem_ker.2 (mem_iterCycles.1 hz).2.1⟩
  let ι : ↥(iterCycles (M.dKR N) M.vertSigned (M.totalPiece N s b)) →ₗ[k]
      M.totalCohomology N s b :=
    (Submodule.mkQ _) ∘ₗ
      (LinearMap.id.restrict (p := iterCycles (M.dKR N) M.vertSigned (M.totalPiece N s b))
        (q := M.totalCycles N s b) hcyc)
  have hι : ∀ z, ι z ∈ LinearMap.ker (M.totalMap N s b (b + 1) rfl) := by
    rintro ⟨z, hz⟩
    obtain ⟨hzP, -, y, hy⟩ := mem_iterCycles.1 hz
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change M.vertSigned z ∈ M.totalBoundaries N s (b + 1)
    exact M.mem_totalBoundaries_of_mem_range N (M.vertSigned_mem_totalPiece N hzP) ⟨y, hy⟩
  let g : ↥(iterCycles (M.dKR N) M.vertSigned (M.totalPiece N s b)) →ₗ[k]
      M.totalHomology N s b :=
    (Submodule.mkQ _) ∘ₗ (ι.codRestrict _ hι)
  have hker : LinearMap.ker g =
      (iterBoundaries (M.dKR N) M.vertSigned (M.totalPiece N s (b - 1))
        (M.totalPiece N s b)).submoduleOf
        (iterCycles (M.dKR N) M.vertSigned (M.totalPiece N s b)) := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = 0 ↔
      z ∈ iterBoundaries (M.dKR N) M.vertSigned (M.totalPiece N s (b - 1)) (M.totalPiece N s b)
    rw [Submodule.Quotient.mk_eq_zero]
    change ι ⟨z, hz⟩ ∈ LinearMap.range (M.totalMap N s (b - 1) b (sub_add_cancel b 1)) ↔ _
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have h1 : (Submodule.Quotient.mk ⟨M.vertSigned v,
          M.vertSigned_mem_totalCycles N (sub_add_cancel b 1) v hv⟩ :
          M.totalCohomology N s b) = Submodule.Quotient.mk ⟨z, hcyc z hz⟩ := hc
      rw [Submodule.Quotient.eq] at h1
      obtain ⟨u, hu, hDu⟩ : M.vertSigned v - z ∈ M.totalBoundaries N s b := h1
      refine mem_iterBoundaries.2 ⟨-u, v, ?_, hv.1, LinearMap.mem_ker.1 hv.2, ?_⟩
      · rw [map_neg]
        have := M.dKR_mem_totalPiece N hu
        rw [sub_add_cancel] at this
        exact neg_mem this
      · rw [map_neg, hDu]
        abel
    · intro h
      obtain ⟨u, v, hu, hv, hDv, rfl⟩ := mem_iterBoundaries.1 h
      have hvc : v ∈ M.totalCycles N s (b - 1) := ⟨hv, LinearMap.mem_ker.2 hDv⟩
      refine ⟨Submodule.Quotient.mk ⟨v, hvc⟩, ?_⟩
      change (Submodule.Quotient.mk ⟨M.vertSigned v,
          M.vertSigned_mem_totalCycles N (sub_add_cancel b 1) v hvc⟩ :
          M.totalCohomology N s b) = Submodule.Quotient.mk ⟨_, hcyc _ hz⟩
      rw [Submodule.Quotient.eq]
      change M.vertSigned v - (M.dKR N u + M.vertSigned v) ∈ M.totalBoundaries N s b
      have h2 : M.vertSigned v - (M.dKR N u + M.vertSigned v) = -(M.dKR N u) := by abel
      rw [h2]
      exact neg_mem (M.mem_totalBoundaries_of_mem_range N hu ⟨u, rfl⟩)
  have hsurj : Function.Surjective g := by
    intro c
    obtain ⟨⟨c', hc'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
    have h0 : (Submodule.Quotient.mk ⟨M.vertSigned z,
        M.vertSigned_mem_totalCycles N rfl z hz⟩ : M.totalCohomology N s (b + 1)) = 0 :=
      LinearMap.mem_ker.1 hc'
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨y, -, hy⟩ : M.vertSigned z ∈ M.totalBoundaries N s (b + 1) := h0
    have hzi : z ∈ iterCycles (M.dKR N) M.vertSigned (M.totalPiece N s b) :=
      mem_iterCycles.2 ⟨hz.1, LinearMap.mem_ker.1 hz.2, y, hy⟩
    exact ⟨⟨z, hzi⟩, rfl⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj)⟩

end BimoduleComplex

end Soergel
