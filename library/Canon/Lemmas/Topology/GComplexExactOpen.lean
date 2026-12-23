/-
The points over which a complex of `G`-vector bundles is exact form an open set.
-/
import Canon.Topology.VectorBundle.GComplex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Exactness of a complex of `G`-vector bundles is an open condition

For a complex `E^•` of `G`-vector bundles on `X`, the points `x` over which the fibres form an
exact complex of vector spaces make up an open subset of `X`: the rank of a homomorphism of
vector bundles cannot drop near a point, and the ranks of two consecutive differentials add up
to the rank of the middle bundle exactly over the points of exactness.

## Main statement

* `Topology.GComplex.isOpen_setOf_forall_kernel_eq_image`
-/

open Bundle Module Filter

namespace Topology

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

namespace GVectorBundle

variable {E F : GVectorBundle.{u, v, w} G X}

/-- The linear map which a homomorphism of `G`-vector bundles induces on the fibres over `x`. -/
private noncomputable def Hom.fibreLin (f : E.Hom F) (x : X) : E.Fiber x →ₗ[ℂ] F.Fiber x :=
  Classical.choose (f.exists_linearMap_mk x)

/-- A homomorphism sends the point `v` of the fibre over `x` to its image under the linear map
of the fibres. -/
private theorem Hom.toFun_mk_fibreLin (f : E.Hom F) (x : X) (v : E.Fiber x) :
    f.toFun ⟨x, v⟩ = ⟨x, f.fibreLin x v⟩ :=
  Classical.choose_spec (f.exists_linearMap_mk x) v

/-- A point of the total space over `y` is a vector of the fibre over `y`. -/
private theorem exists_mk_eq (z : TotalSpace ℂ E.Fiber) {y : X} (h : z.proj = y) :
    ∃ v : E.Fiber y, (⟨y, v⟩ : TotalSpace ℂ E.Fiber) = z := by
  subst h
  exact ⟨z.2, rfl⟩

/-- The vector of the fibre over a point `y` of the base set of a trivialization with given
coordinates. -/
private noncomputable def coordInv {n : ℕ} (e : Trivialization (Fin n → ℂ) (π ℂ E.Fiber))
    {y : X} (hy : y ∈ e.baseSet) (c : Fin n → ℂ) : E.Fiber y :=
  Classical.choose (exists_mk_eq (e.toOpenPartialHomeomorph.symm (y, c))
    (e.proj_symm_apply' hy))

/-- The inverse of a trivialization, over a point of its base set. -/
private theorem mk_coordInv {n : ℕ} (e : Trivialization (Fin n → ℂ) (π ℂ E.Fiber))
    {y : X} (hy : y ∈ e.baseSet) (c : Fin n → ℂ) :
    (⟨y, coordInv e hy c⟩ : TotalSpace ℂ E.Fiber) = e.toOpenPartialHomeomorph.symm (y, c) :=
  Classical.choose_spec (exists_mk_eq (e.toOpenPartialHomeomorph.symm (y, c))
    (e.proj_symm_apply' hy))

/-- The coordinates of the fibre over a point of the base set of a trivialization which is
linear on the fibres. -/
private noncomputable def coord {n : ℕ} (e : Trivialization (Fin n → ℂ) (π ℂ E.Fiber))
    (he : ∀ y ∈ e.baseSet, IsLinearMap ℂ fun v : E.Fiber y => (e ⟨y, v⟩).2) {y : X}
    (hy : y ∈ e.baseSet) : E.Fiber y ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun v := (e ⟨y, v⟩).2
  map_add' := (he y hy).map_add
  map_smul' := (he y hy).map_smul
  invFun := coordInv e hy
  left_inv v := by
    have hsrc : (⟨y, v⟩ : TotalSpace ℂ E.Fiber) ∈ e.source := e.mem_source.2 hy
    have h1 : (y, (e ⟨y, v⟩).2) = e ⟨y, v⟩ := e.mk_proj_snd' (x := ⟨y, v⟩) hy
    have h2 : (⟨y, coordInv e hy (e ⟨y, v⟩).2⟩ : TotalSpace ℂ E.Fiber) = ⟨y, v⟩ := by
      rw [mk_coordInv, h1]
      exact e.toOpenPartialHomeomorph.left_inv hsrc
    exact TotalSpace.mk_inj.1 h2
  right_inv c := by
    show (e ⟨y, coordInv e hy c⟩).2 = c
    rw [mk_coordInv, e.apply_symm_apply' hy]

/-- The fibres of a `G`-vector bundle are of finite dimension. -/
private theorem fibre_finiteDimensional (E : GVectorBundle.{u, v, w} G X) (x : X) :
    FiniteDimensional ℂ (E.Fiber x) := by
  obtain ⟨n, e, hx, he⟩ := E.exists_trivialization x
  exact LinearEquiv.finiteDimensional (coord e he hx).symm

/-- The dimension of the fibres of a `G`-vector bundle is locally constant. -/
private theorem eventually_finrank_fibre_eq (E : GVectorBundle.{u, v, w} G X) (x : X) :
    ∀ᶠ y in nhds x, finrank ℂ (E.Fiber y) = finrank ℂ (E.Fiber x) := by
  obtain ⟨n, e, hx, he⟩ := E.exists_trivialization x
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  rw [(coord e he hy).finrank_eq, (coord e he hx).finrank_eq]

/-- **The rank of a homomorphism of `G`-vector bundles does not drop near a point.**  If the
images of `r` vectors of the fibre over `x` are linearly independent, the linear maps of the
fibres over the points near `x` have rank at least `r`. -/
private theorem Hom.eventually_le_finrank_range (f : E.Hom F) (x : X) {r : ℕ}
    (b : Fin r → E.Fiber x) (hb : LinearIndependent ℂ fun j => f.fibreLin x (b j)) :
    ∀ᶠ y in nhds x, r ≤ finrank ℂ (LinearMap.range (f.fibreLin y)) := by
  obtain ⟨n₀, e₀, hx₀, he₀⟩ := E.exists_trivialization x
  obtain ⟨n₁, e₁, hx₁, he₁⟩ := F.exists_trivialization x
  have key : ∀ y (hy₀ : y ∈ e₀.baseSet) (hy₁ : y ∈ e₁.baseSet) (c : Fin n₀ → ℂ),
      (e₁ (f.toFun (e₀.toOpenPartialHomeomorph.symm (y, c)))).2 =
        coord e₁ he₁ hy₁ (f.fibreLin y (coordInv e₀ hy₀ c)) := by
    intro y hy₀ hy₁ c
    rw [← mk_coordInv e₀ hy₀, f.toFun_mk_fibreLin]
    rfl
  have hcont : ContinuousAt (fun y (j : Fin r) =>
      (e₁ (f.toFun (e₀.toOpenPartialHomeomorph.symm (y, coord e₀ he₀ hx₀ (b j))))).2) x := by
    refine continuousAt_pi.2 fun j => ?_
    have h1 : ContinuousAt (fun y : X =>
        e₀.toOpenPartialHomeomorph.symm (y, coord e₀ he₀ hx₀ (b j))) x :=
      (e₀.toOpenPartialHomeomorph.continuousAt_symm (e₀.mem_target.mpr hx₀)).comp
        (by fun_prop)
    have h2 : ContinuousAt (fun y : X =>
        f.toFun (e₀.toOpenPartialHomeomorph.symm (y, coord e₀ he₀ hx₀ (b j)))) x :=
      f.continuous_toFun.continuousAt.comp h1
    have hsrc : f.toFun (e₀.toOpenPartialHomeomorph.symm (x, coord e₀ he₀ hx₀ (b j))) ∈
        e₁.source := by
      rw [← mk_coordInv e₀ hx₀, f.toFun_mk_fibreLin]
      exact e₁.mem_source.2 hx₁
    have h3 : ContinuousAt (fun y : X =>
        e₁ (f.toFun (e₀.toOpenPartialHomeomorph.symm (y, coord e₀ he₀ hx₀ (b j))))) x :=
      ContinuousAt.comp (f := fun y : X =>
        f.toFun (e₀.toOpenPartialHomeomorph.symm (y, coord e₀ he₀ hx₀ (b j))))
        (e₁.toOpenPartialHomeomorph.continuousAt hsrc) h2
    exact continuousAt_snd.comp h3
  have hind : LinearIndependent ℂ fun j : Fin r =>
      (e₁ (f.toFun (e₀.toOpenPartialHomeomorph.symm (x, coord e₀ he₀ hx₀ (b j))))).2 := by
    have h : (fun j : Fin r =>
        (e₁ (f.toFun (e₀.toOpenPartialHomeomorph.symm (x, coord e₀ he₀ hx₀ (b j))))).2) =
        fun j => coord e₁ he₁ hx₁ (f.fibreLin x (b j)) := by
      funext j
      rw [key x hx₀ hx₁]
      congr 2
      exact (coord e₀ he₀ hx₀).symm_apply_apply (b j)
    rw [h]
    exact hb.map' (coord e₁ he₁ hx₁ : F.Fiber x →ₗ[ℂ] (Fin n₁ → ℂ))
      (LinearMap.ker_eq_bot.2 (coord e₁ he₁ hx₁).injective)
  filter_upwards [hcont.eventually hind.eventually, e₀.open_baseSet.mem_nhds hx₀,
    e₁.open_baseSet.mem_nhds hx₁] with y hy hy₀ hy₁
  have hy' : LinearIndependent ℂ fun j : Fin r =>
      coord e₁ he₁ hy₁ (f.fibreLin y (coordInv e₀ hy₀ (coord e₀ he₀ hx₀ (b j)))) := by
    have h : (fun j : Fin r =>
        (e₁ (f.toFun (e₀.toOpenPartialHomeomorph.symm (y, coord e₀ he₀ hx₀ (b j))))).2) =
        fun j => coord e₁ he₁ hy₁ (f.fibreLin y (coordInv e₀ hy₀ (coord e₀ he₀ hx₀ (b j)))) := by
      funext j
      rw [key y hy₀ hy₁]
    rw [← h]
    exact hy
  have hrange : LinearIndependent ℂ fun j : Fin r =>
      (f.fibreLin y).rangeRestrict (coordInv e₀ hy₀ (coord e₀ he₀ hx₀ (b j))) := by
    refine LinearIndependent.of_comp
      ((coord e₁ he₁ hy₁ : F.Fiber y →ₗ[ℂ] (Fin n₁ → ℂ)) ∘ₗ
        (LinearMap.range (f.fibreLin y)).subtype) ?_
    exact hy'
  have := fibre_finiteDimensional F y
  simpa using hrange.fintype_card_le_finrank

end GVectorBundle

namespace GComplex

open GVectorBundle

/-- The composite of the linear maps of the fibres of two consecutive differentials is zero. -/
private theorem fibreLin_d_fibreLin_d (E : GComplex.{u, v, w} G X) (i : ℤ) (y : X)
    (v : (E.obj i).Fiber y) : (E.d (i + 1)).fibreLin y ((E.d i).fibreLin y v) = 0 := by
  have h := E.d_comp_d i ⟨y, v⟩
  rw [(E.d i).toFun_mk_fibreLin, (E.d (i + 1)).toFun_mk_fibreLin] at h
  exact TotalSpace.mk_inj.1 h

/-- Exactness of the fibres over `y` in one degree, in terms of the linear maps of the
fibres. -/
private theorem kernel_eq_image_iff (E : GComplex.{u, v, w} G X) (i : ℤ) (y : X) :
    {z : TotalSpace ℂ (E.obj (i + 1)).Fiber |
        z.proj = y ∧ (E.d (i + 1)).toFun z = ⟨z.proj, 0⟩} = (E.d i).toFun '' {w | w.proj = y} ↔
      LinearMap.ker ((E.d (i + 1)).fibreLin y) = LinearMap.range ((E.d i).fibreLin y) := by
  constructor
  · intro h
    ext v
    have hv : (⟨y, v⟩ : TotalSpace ℂ (E.obj (i + 1)).Fiber) ∈
        {z : TotalSpace ℂ (E.obj (i + 1)).Fiber |
          z.proj = y ∧ (E.d (i + 1)).toFun z = ⟨z.proj, 0⟩} ↔
        (⟨y, v⟩ : TotalSpace ℂ (E.obj (i + 1)).Fiber) ∈ (E.d i).toFun '' {w | w.proj = y} := by
      rw [h]
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv0
      obtain ⟨w, hw, hwv⟩ := hv.1 ⟨rfl, by rw [(E.d (i + 1)).toFun_mk_fibreLin, hv0]⟩
      obtain ⟨p, a⟩ := w
      obtain rfl : p = y := hw
      rw [(E.d i).toFun_mk_fibreLin] at hwv
      exact ⟨a, TotalSpace.mk_inj.1 hwv⟩
    · rintro ⟨a, rfl⟩
      exact fibreLin_d_fibreLin_d E i y a
  · intro h
    ext z
    obtain ⟨p, v⟩ := z
    constructor
    · rintro ⟨hp, hz⟩
      obtain rfl : p = y := hp
      rw [(E.d (i + 1)).toFun_mk_fibreLin] at hz
      have hv : v ∈ LinearMap.range ((E.d i).fibreLin p) := by
        rw [← h, LinearMap.mem_ker]
        exact TotalSpace.mk_inj.1 hz
      obtain ⟨a, rfl⟩ := hv
      exact ⟨⟨p, a⟩, rfl, (E.d i).toFun_mk_fibreLin p a⟩
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨q, a⟩ := w
      obtain rfl : q = y := hw
      rw [(E.d i).toFun_mk_fibreLin] at hwz
      rw [← hwz]
      refine ⟨rfl, ?_⟩
      rw [(E.d (i + 1)).toFun_mk_fibreLin, fibreLin_d_fibreLin_d]

/-- A finite-dimensional range has a family of vectors whose images are a basis of it. -/
private theorem exists_linearIndependent_comp {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (L : V →ₗ[ℂ] W) :
    ∃ b : Fin (finrank ℂ (LinearMap.range L)) → V, LinearIndependent ℂ fun j => L (b j) := by
  have hB := (Module.finBasis ℂ (LinearMap.range L)).linearIndependent
  choose b hb using fun j => (Module.finBasis ℂ (LinearMap.range L) j).2
  refine ⟨b, ?_⟩
  have h : (fun j => L (b j)) =
      fun j => (LinearMap.range L).subtype (Module.finBasis ℂ (LinearMap.range L) j) := by
    funext j
    exact hb j
  rw [h]
  exact hB.map' _ (Submodule.ker_subtype _)

/-- Exactness in one degree of the fibres of a complex of `G`-vector bundles is an open
condition. -/
private theorem eventually_ker_eq_range (E : GComplex.{u, v, w} G X) (i : ℤ) {x : X}
    (hx : LinearMap.ker ((E.d (i + 1)).fibreLin x) = LinearMap.range ((E.d i).fibreLin x)) :
    ∀ᶠ y in nhds x,
      LinearMap.ker ((E.d (i + 1)).fibreLin y) = LinearMap.range ((E.d i).fibreLin y) := by
  have := fibre_finiteDimensional (E.obj (i + 1)) x
  have := fibre_finiteDimensional (E.obj (i + 1 + 1)) x
  obtain ⟨b, hb⟩ := exists_linearIndependent_comp ((E.d i).fibreLin x)
  obtain ⟨c, hc⟩ := exists_linearIndependent_comp ((E.d (i + 1)).fibreLin x)
  have hsum := LinearMap.finrank_range_add_finrank_ker ((E.d (i + 1)).fibreLin x)
  rw [hx] at hsum
  filter_upwards [(E.d i).eventually_le_finrank_range x b hb,
    (E.d (i + 1)).eventually_le_finrank_range x c hc,
    eventually_finrank_fibre_eq (E.obj (i + 1)) x] with y hy₁ hy₂ hy₃
  have := fibre_finiteDimensional (E.obj (i + 1)) y
  have hsum' := LinearMap.finrank_range_add_finrank_ker ((E.d (i + 1)).fibreLin y)
  have hle : LinearMap.range ((E.d i).fibreLin y) ≤ LinearMap.ker ((E.d (i + 1)).fibreLin y) := by
    rintro _ ⟨a, rfl⟩
    exact fibreLin_d_fibreLin_d E i y a
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

/-- **Exactness is an open condition.**  The points `x` over which the fibres of a complex of
`G`-vector bundles form an exact complex of vector spaces (in each degree the points over `x`
that `d` sends to zero are the images under `d` of the points over `x`) make up an open subset
of `X`. -/
theorem isOpen_setOf_forall_kernel_eq_image (E : GComplex.{u, v, w} G X) :
    IsOpen {x : X | ∀ i : ℤ, {z : TotalSpace ℂ (E.obj (i + 1)).Fiber |
      z.proj = x ∧ (E.d (i + 1)).toFun z = ⟨z.proj, 0⟩} = (E.d i).toFun '' {y | y.proj = x}} := by
  have hfin : ((fun i : ℤ => i + 1) ⁻¹' {i : ℤ | ∃ x, Nontrivial ((E.obj i).Fiber x)}).Finite :=
    E.finite_nontrivial.preimage (add_left_injective (1 : ℤ)).injOn
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hx' : ∀ i : ℤ,
      LinearMap.ker ((E.d (i + 1)).fibreLin x) = LinearMap.range ((E.d i).fibreLin x) :=
    fun i => (kernel_eq_image_iff E i x).1 (hx i)
  have hev : ∀ᶠ y in nhds x,
      ∀ i ∈ (fun i : ℤ => i + 1) ⁻¹' {i : ℤ | ∃ x, Nontrivial ((E.obj i).Fiber x)},
      LinearMap.ker ((E.d (i + 1)).fibreLin y) = LinearMap.range ((E.d i).fibreLin y) :=
    (hfin.eventually_all).2 fun i _ => eventually_ker_eq_range E i (hx' i)
  filter_upwards [hev] with y hy i
  refine (kernel_eq_image_iff E i y).2 ?_
  by_cases hi : ∃ x, Nontrivial ((E.obj (i + 1)).Fiber x)
  · exact hy i hi
  · have : Subsingleton ((E.obj (i + 1)).Fiber y) :=
      not_nontrivial_iff_subsingleton.1 fun h => hi ⟨y, h⟩
    exact Subsingleton.elim _ _

end GComplex

end Topology
