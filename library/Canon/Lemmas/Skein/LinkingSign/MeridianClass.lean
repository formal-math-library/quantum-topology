/-
The class of a null-homologous cycle in the complement of the centre lines of a family of bands.
-/
import Canon.Lemmas.GroupTheory.SignCharacterMeridians
import Canon.Lemmas.Skein.LinkingSign.CoreTubes

/-!
# Meridian signs and the class of a null-homologous cycle

Let `c` be a family of bands in an oriented Hausdorff three-manifold `M`.  A path transport `ρ`
with values in the signs on the complement of the centre lines of `c` has a *meridian sign* at
every band (`Skein.meridianSign`): `1` if `ρ` extends over the centre line of the band and `-1`
if it does not.  It is the value of `ρ` on the meridian of a tube along the centre line.

A cycle in the complement of the centre lines which is null-homologous modulo two in `M` has,
modulo two, the class of a sum of meridians of `c`
(`Skein.IsBandFamily.exists_finset_prod_meridianSign`): there is a set `S` of bands such that
every transport `ρ` on the complement has, on the cycle, the product of its meridian signs at
the bands of `S`.

## Main definitions and results

* `PathTransport.commGroup`: the commutative group of the path transports with values in a
  commutative group.
* `Skein.meridianSign c j ρ`: the meridian sign of the transport `ρ` at the `j`-th band.
* `Skein.IsBandFamily.meridianSign_eq_toFun_meridianPath`: it is the value on the meridian of a
  tube.
* `Skein.IsBandFamily.exists_finset_prod_meridian_eq`,
  `Skein.IsBandFamily.exists_finset_prod_meridianSign`: the class of a null-homologous cycle,
  read on the meridians of given tubes and through the meridian signs.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace PathTransport

universe u v

variable {X : Type u} [TopologicalSpace X] {A : Type v} [CommGroup A]

/-- The path transport with values in a commutative group all of whose values are `1`. -/
def one : PathTransport X A where
  toFun _ := 1
  map_trans _ _ := (one_mul 1).symm
  map_homotopic _ := rfl

/-- The inverse of a path transport with values in a commutative group: the transport of a
path is the inverse of its transport. -/
def inv (τ : PathTransport X A) : PathTransport X A where
  toFun γ := (τ.toFun γ)⁻¹
  map_trans γ γ' := by rw [τ.map_trans, mul_inv]
  map_homotopic hγ := by rw [τ.map_homotopic hγ]

/-- The path transports with values in a commutative group form a commutative group under the
product of the values. -/
@[reducible]
def commGroup : CommGroup (PathTransport X A) where
  mul := mul
  one := one
  inv := inv
  mul_assoc _ _ _ := ext' fun _ => mul_assoc _ _ _
  one_mul _ := ext' fun _ => one_mul _
  mul_one _ := ext' fun _ => mul_one _
  inv_mul_cancel _ := ext' fun _ => inv_mul_cancel _
  mul_comm _ _ := ext' fun _ => mul_comm _ _

end PathTransport

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}
  {c : Fin m → ℝ × ℝ → M}

open Classical in
/-- The **meridian sign** at the `j`-th band of a path transport `ρ` with values in the signs on
the complement of the centre lines of a family of bands: `1` if `ρ` is the restriction of a
path transport on the complement of the other centre lines, that is, if `ρ` extends over the
`j`-th centre line, and `-1` if it is not.  It is the value of `ρ` on the meridian of a tube
along the `j`-th centre line. -/
def meridianSign (c : Fin m → ℝ × ℝ → M) (j : Fin m) (ρ : PathTransport ↥(coreSet c)ᶜ ℤˣ) :
    ℤˣ :=
  if ∃ ρ' : PathTransport ↥(coreSetOff c j)ᶜ ℤˣ, ρ'.comap (coreComplInclusion c j) = ρ then 1
  else -1

/-- The meridian sign is `1` exactly if the transport extends over the centre line. -/
theorem meridianSign_eq_one_iff {j : Fin m} {ρ : PathTransport ↥(coreSet c)ᶜ ℤˣ} :
    meridianSign c j ρ = 1 ↔
      ∃ ρ' : PathTransport ↥(coreSetOff c j)ᶜ ℤˣ, ρ'.comap (coreComplInclusion c j) = ρ := by
  unfold meridianSign
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- The meridian sign is `-1` exactly if the transport does not extend over the centre line. -/
theorem meridianSign_eq_neg_one_iff {j : Fin m} {ρ : PathTransport ↥(coreSet c)ᶜ ℤˣ} :
    meridianSign c j ρ = -1 ↔
      ¬∃ ρ' : PathTransport ↥(coreSetOff c j)ᶜ ℤˣ, ρ'.comap (coreComplInclusion c j) = ρ := by
  unfold meridianSign
  split_ifs with h
  · exact iff_of_false (by decide) (not_not.2 h)
  · exact iff_of_true rfl h

namespace IsBandFamily

variable {ν : Fin m → ℝ × ℂ → M}

/-- **The meridian sign is the value on the meridian of a tube.**  Let `ν j` be pairwise
disjoint tubes along the centre lines of a family of bands `c` of a Hausdorff manifold.  The
meridian sign at the `j`-th band of a path transport on the complement of the centre lines is
its value on the meridian `t ↦ ν j (0, e^{2πit})` of the `j`-th tube. -/
theorem meridianSign_eq_toFun_meridianPath [T2Space M] (hc : IsBandFamily I c)
    (h : ∀ i, FundamentalGroup.IsTubeMap (ν i))
    (hd : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j)))
    (hν : ∀ i (s : ℝ), ν i (2 * Real.pi * s, 0) = c i (s, 0)) (j : Fin m)
    (ρ : PathTransport ↥(coreSet c)ᶜ ℤˣ) :
    meridianSign c j ρ =
      ρ.toFun (PathTransport.meridianPath (h j) (apply_mem_compl_coreSet h hd hν j)) := by
  have key := PathTransport.toFun_meridianPath_eq_neg_one_iff (h j)
    hc.isClosed_coreSet.isOpen_compl (compl_subset_compl.2 (coreSetOff_subset_coreSet c j))
    (range_subset_compl_coreSetOff hd hν j) (compl_coreSetOff_diff_eq hd hν j) ρ
  rcases Int.units_eq_one_or
    (ρ.toFun (PathTransport.meridianPath (h j) (apply_mem_compl_coreSet h hd hν j))) with h1 | h1
  · rw [h1]
    refine meridianSign_eq_one_iff.2 (not_not.1 fun hno => ?_)
    have h2 := key.2 hno
    rw [h1] at h2
    exact absurd h2 (by decide)
  · rw [h1]
    exact meridianSign_eq_neg_one_iff.2 (key.1 h1)

/-- **The class of a null-homologous cycle in the complement of the centre lines**, read on
the meridians of tubes.  Let `ν j` be pairwise disjoint tubes along the centre lines of a family
of bands `c` of a Hausdorff space `M` and `g i` finitely many loops in the complement of the
centre lines which are null-homologous modulo two in `M`, taken together: every path transport
of `M` with values in the signs has the product `1` over them.  Then there is a set `S` of
bands such that every path transport on the complement of the centre lines has, over the loops,
the product of its values on the meridians `t ↦ ν j (0, e^{2πit})` of the tubes of `S`. -/
theorem exists_finset_prod_meridian_eq [T2Space M] (h : ∀ i, FundamentalGroup.IsTubeMap (ν i))
    (hd : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j)))
    (hν : ∀ i (s : ℝ), ν i (2 * Real.pi * s, 0) = c i (s, 0))
    {ι : Type*} [Fintype ι] {y : ι → ↥(coreSet c)ᶜ} (g : ∀ i, Path (y i) (y i))
    (hnull : ∀ ρ : PathTransport M ℤˣ,
      ∏ i, ρ.toFun ((g i).map continuous_subtype_val) = 1) :
    ∃ S : Finset (Fin m), ∀ τ : PathTransport ↥(coreSet c)ᶜ ℤˣ,
      ∏ i, τ.toFun (g i) = ∏ j ∈ S,
        τ.toFun (PathTransport.meridianPath (h j) (apply_mem_compl_coreSet h hd hν j)) := by
  have hcl : ∀ i, IsClosed (range fun s : ℝ => ν i (s, 0)) := by
    intro i
    have hper : Function.Periodic (fun s : ℝ => ν i (s, 0)) (2 * Real.pi) :=
      fun s => (h i).periodic s 0
    have hK : IsCompact (range fun s : ℝ => ν i (s, 0)) := by
      rw [← hper.image_Icc (by positivity) 0]
      exact isCompact_Icc.image ((h i).continuous.comp (by fun_prop))
    exact hK.isClosed
  let _ : CommGroup (PathTransport ↥(coreSet c)ᶜ ℤˣ) := PathTransport.commGroup
  -- the values on the meridians and the product over the loops, as homomorphisms
  let mer : PathTransport ↥(coreSet c)ᶜ ℤˣ →* (Fin m → ℤˣ) :=
    { toFun := fun τ j =>
        τ.toFun (PathTransport.meridianPath (h j) (apply_mem_compl_coreSet h hd hν j))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let e : PathTransport ↥(coreSet c)ᶜ ℤˣ →* ℤˣ :=
    { toFun := fun τ => ∏ i, τ.toFun (g i)
      map_one' := Finset.prod_const_one
      map_mul' := fun _ _ => Finset.prod_mul_distrib }
  -- a transport trivial on all meridians extends to the manifold
  have hker : ∀ τ : PathTransport ↥(coreSet c)ᶜ ℤˣ, mer τ = 1 → e τ = 1 := by
    intro τ hτ
    obtain ⟨ρ, rfl⟩ := PathTransport.exists_comap_val_eq_of_tubes_of_eq
      (coreSet_eq_iUnion_range hν) h hd hcl τ fun i =>
        ⟨_, PathTransport.meridianPath (h i) (apply_mem_compl_coreSet h hd hν i),
          fun s => PathTransport.coe_meridianPath (h i) _ s, congrFun hτ i⟩
    exact hnull ρ
  exact MonoidHom.exists_finset_prod_eq_of_forall_eq_one mer e hker

/-- **The class of a null-homologous cycle in the complement of the centre lines.**  Let `c` be
a family of bands in an oriented Hausdorff three-manifold `M` and `g i` finitely many loops in
the complement of its centre lines which are null-homologous modulo two in `M`, taken together:
every path transport of `M` with values in the signs has the product `1` over them.  Then the
loops have, modulo two, the class of a sum of meridians of `c`: there is a set `S` of bands
such that every path transport `ρ` on the complement of the centre lines has, over the loops,
the product of its meridian signs at the bands of `S`. -/
theorem exists_finset_prod_meridianSign [T2Space M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (hc : IsBandFamily I c)
    {ι : Type*} [Fintype ι] {y : ι → ↥(coreSet c)ᶜ} (g : ∀ i, Path (y i) (y i))
    (hnull : ∀ ρ : PathTransport M ℤˣ,
      ∏ i, ρ.toFun ((g i).map continuous_subtype_val) = 1) :
    ∃ S : Finset (Fin m), ∀ ρ : PathTransport ↥(coreSet c)ᶜ ℤˣ,
      ∏ i, ρ.toFun (g i) = ∏ j ∈ S, meridianSign c j ρ := by
  obtain ⟨ν, h, hd, -, hν⟩ := hc.exists_isTubeMap_cores o hE isOpen_univ (subset_univ _)
  obtain ⟨S, hS⟩ := exists_finset_prod_meridian_eq h hd hν g hnull
  refine ⟨S, fun ρ => (hS ρ).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
  exact (hc.meridianSign_eq_toFun_meridianPath h hd hν j ρ).symm

end IsBandFamily

end Skein
