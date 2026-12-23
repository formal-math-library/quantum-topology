/-
The PBW basis of the specialised De Concini–Kac form.
-/
import Canon.Lemmas.QuantumGroup.DCK.FormBasis
import Canon.Lemmas.QuantumGroup.DCK.Specialisation

/-!
# The PBW basis of the specialised form

At a good value `ζ` of the parameter:

* `Uq.exists_basis_specMonomial`: the classes of the monomials `ω(E^a) K_μ E^b` of a
  longest word are a basis of `U_ζ`;
* `Uq.braidSpec`: the braid automorphisms descend to automorphisms of `U_ζ`.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] {C : CartanDatum I}
  {ζ : kˣ} (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
include hζ

/-- The monomials of a word lie in the form over the functions regular at `ζ`. -/
theorem dckMonomial_mem_dckLocalForm {w : List I} (hw : C.IsLongestWord w) (p) :
    dckMonomial hC genericParameter_not_root w p ∈ dckLocalForm k C ζ := by
  rw [Subalgebra.mem_restrictScalars, ← Subalgebra.mem_toSubmodule,
    ← span_dckMonomial_eq_dckForm hC genericParameter_not_root (isFormRing_regularAt hζ) hw]
  exact Submodule.subset_span ⟨p, rfl⟩

/-- The class of a monomial in `U_ζ`. -/
def specMonomial {w : List I} (hw : C.IsLongestWord w)
    (p : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    deConciniKacSpecialization k C ζ :=
  dckLocalMk k C ζ ⟨_, dckMonomial_mem_dckLocalForm hC hζ hw p⟩

/-- The classes of the monomials span `U_ζ`. -/
theorem span_specMonomial {w : List I} (hw : C.IsLongestWord w) :
    Submodule.span k (Set.range (specMonomial hC hζ hw)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨x, hx⟩, rfl⟩ := dckLocalMk_surjective z
  have hspan := SetLike.ext_iff.mp
    (span_dckMonomial_eq_dckForm hC genericParameter_not_root (isFormRing_regularAt hζ) hw)
  have hx' := (hspan x).mpr hx
  suffices H : ∀ h : x ∈ dckLocalForm k C ζ, dckLocalMk k C ζ ⟨x, h⟩ ∈
      Submodule.span k (Set.range (specMonomial hC hζ hw)) from H hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    exact fun _ => Submodule.subset_span ⟨p, rfl⟩
  | zero =>
    intro h
    have : (⟨0, h⟩ : dckLocalForm k C ζ) = 0 := rfl
    rw [this, map_zero]
    exact zero_mem _
  | add y z hy hz ihy ihz =>
    intro h
    have hy' : y ∈ dckLocalForm k C ζ := (hspan y).mp hy
    have hz' : z ∈ dckLocalForm k C ζ := (hspan z).mp hz
    have : (⟨y + z, h⟩ : dckLocalForm k C ζ) = ⟨y, hy'⟩ + ⟨z, hz'⟩ := rfl
    rw [this, map_add]
    exact add_mem (ihy hy') (ihz hz')
  | smul s y hy ih =>
    intro h
    have hy' : y ∈ dckLocalForm k C ζ := (hspan y).mp hy
    have e : s • y = (s : RatFunc k) • y := (IsScalarTower.algebraMap_smul (RatFunc k) s y).symm
    have h' : (s : RatFunc k) • y ∈ dckLocalForm k C ζ := e ▸ h
    have e2 : (⟨_, h⟩ : dckLocalForm k C ζ) = ⟨_, h'⟩ := Subtype.ext e
    refine (congrArg (fun u => dckLocalMk k C ζ u ∈ _) e2).mpr ?_
    have := dckLocalMk_smul s ⟨y, hy'⟩ h'
    exact (congrArg (fun u => u ∈ Submodule.span k (Set.range (specMonomial hC hζ hw))) this).mpr
      (Submodule.smul_mem _ _ (ih hy'))

/-- The classes of the monomials are linearly independent. -/
theorem linearIndependent_specMonomial {w : List I} (hw : C.IsLongestWord w) :
    LinearIndependent k (specMonomial hC hζ hw) := by
  obtain ⟨b, hb⟩ := exists_basis_dckMonomial hC (genericParameter_not_root (k := k)) hw
  rw [linearIndependent_iff']
  intro s c hc p hp
  have hzero : dckLocalMk k C ζ (∑ p ∈ s, c p • (⟨_, dckMonomial_mem_dckLocalForm hC hζ hw p⟩ :
      dckLocalForm k C ζ)) = 0 := by
    rw [map_sum]
    simp only [map_smul]
    exact hc
  obtain ⟨y, hy, hxy⟩ := exists_eq_smul_of_dckLocalMk_eq_zero hzero
  obtain ⟨r, hr⟩ := dckMonomial_repr_mem_range hC genericParameter_not_root
    (isFormRing_regularAt hζ) hw b hb (Subalgebra.mem_restrictScalars k |>.mp hy) p
  have hcoord := congrArg (fun z => b.repr z p) hxy
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, Finsupp.finsetSum_apply,
    ← algebraMap_smul (RatFunc k) (c _), map_smul, Finsupp.smul_apply, ← congrFun hb _,
    b.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    if_pos hp, ← hr] at hcoord
  have h1 : algebraMap k (RatFunc k) (c p) =
      (((⟨RatFunc.X, by rw [← RatFunc.algebraMap_X]; exact algebraMap_mem_regularAt _⟩ :
          regularAt k (ζ : k)) - algebraMap k (regularAt k (ζ : k)) (ζ : k)) * r :
        regularAt k (ζ : k)) := by
    rw [hcoord, MulMemClass.coe_mul, AddSubgroupClass.coe_sub, Subalgebra.coe_algebraMap,
      RatFunc.algebraMap_eq_C]
    rfl
  have h2 : algebraMap k (regularAt k (ζ : k)) (c p) = _ := Subtype.ext h1
  have h3 := congrArg (evalAt k (ζ : k)) h2
  rw [AlgHom.commutes, map_mul, map_sub, AlgHom.commutes] at h3
  have hX : evalAt k (ζ : k)
      (⟨RatFunc.X, by rw [← RatFunc.algebraMap_X]; exact algebraMap_mem_regularAt _⟩) = ζ :=
    RatFunc.eval_X (RingHom.id k) (ζ : k)
  rw [hX, show algebraMap k k (ζ : k) = (ζ : k) from rfl, sub_self, zero_mul] at h3
  exact h3

/-- **PBW basis of `U_ζ`.** -/
theorem exists_basis_specMonomial {w : List I} (hw : C.IsLongestWord w) :
    ∃ b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
      (deConciniKacSpecialization k C ζ), ⇑b = specMonomial hC hζ hw :=
  ⟨Module.Basis.mk (linearIndependent_specMonomial hC hζ hw) (span_specMonomial hC hζ hw).ge,
    Module.Basis.coe_mk _ _⟩

/-- The braid automorphisms preserve the form over the functions regular at `ζ`. -/
theorem braid_mem_dckLocalForm (i : I)
    (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
    (hx : x ∈ dckLocalForm k C ζ) :
    (braid (RatFunc k) (genericParameter k) hC genericParameter_not_root i).toAlgHom x ∈
      dckLocalForm k C ζ :=
  braid_mem_dckForm (isFormRing_regularAt hζ) hC genericParameter_not_root i hx

/-- So do their inverses. -/
theorem braid_symm_mem_dckLocalForm (i : I)
    (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
    (hx : x ∈ dckLocalForm k C ζ) :
    (braid (RatFunc k) (genericParameter k) hC genericParameter_not_root i).symm.toAlgHom x ∈
      dckLocalForm k C ζ :=
  braid_symm_mem_dckForm (isFormRing_regularAt hζ) hC genericParameter_not_root i hx

/-- The braid automorphism `T_i` of `U_ζ`. -/
def braidSpec (i : I) : deConciniKacSpecialization k C ζ ≃ₐ[k]
    deConciniKacSpecialization k C ζ :=
  AlgEquiv.ofAlgHom (dckDescend _ (braid_mem_dckLocalForm hC hζ i))
    (dckDescend _ (braid_symm_mem_dckLocalForm hC hζ i))
    (AlgHom.ext fun z => by
      obtain ⟨x, rfl⟩ := dckLocalMk_surjective z
      rw [AlgHom.comp_apply, dckDescend_mk, dckDescend_mk]
      exact congrArg (dckLocalMk k C ζ) (Subtype.ext (AlgEquiv.apply_symm_apply _ _)))
    (AlgHom.ext fun z => by
      obtain ⟨x, rfl⟩ := dckLocalMk_surjective z
      rw [AlgHom.comp_apply, dckDescend_mk, dckDescend_mk]
      exact congrArg (dckLocalMk k C ζ) (Subtype.ext (AlgEquiv.symm_apply_apply _ _)))

/-- `T_i` on `U_ζ` is the reduction of `T_i`. -/
theorem braidSpec_mk (i : I) (x : dckLocalForm k C ζ) :
    braidSpec hC hζ i (dckLocalMk k C ζ x) = dckLocalMk k C ζ ⟨_, braid_mem_dckLocalForm hC hζ i x x.2⟩ :=
  dckDescend_mk _ _ x

end Uq

end QuantumGroup
