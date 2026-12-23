/-
Every element of a semisimple Lie algebra is conjugate into a given Borel subalgebra.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.ConeGeometry
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.PrincipalPinning

/-!
# Elements of Borel subalgebras

Let `G = Spec H` be connected semisimple.  The nilpotent part `n` of an element `x` of `Lie G` is
an eigenvector of eigenvalue `2` of a semisimple element `h` that commutes with the semisimple part
`s`.  A point of `G` carries `s` and `h` into the Lie algebra of a given torus, and one of the Weyl
group then carries `n` into the positive root vectors.

## Main results

* `StatementNotions.exists_lie_semisimplePart`: the element `h`.
* `StatementNotions.exists_adjoint_mem_borelSubalgebra`: `x` is conjugate into a Borel subalgebra.
-/

noncomputable section

open HopfAlgebra Module WithConv

universe u

namespace StatementNotions

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- A semisimple endomorphism splits the space into its kernel and its range. -/
theorem exists_eq_add_of_isSemisimple {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {T : Module.End K V} (hT : T.IsSemisimple) (v : V) :
    ∃ a b, T a = 0 ∧ v = a + T b := by
  obtain ⟨q, hq, hc⟩ := Module.End.isSemisimple_iff.1 hT (LinearMap.ker T) fun x hx ↦ by
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker.1 hx, map_zero]
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := v))
  have hinj : Function.Injective (T.restrict hq) := (injective_iff_map_eq_zero _).2 fun y hy ↦
    Subtype.ext (Submodule.disjoint_def.1 hc.disjoint y (congrArg Subtype.val hy) y.2)
  obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨b, hb⟩
  exact ⟨a, y, ha, congrArg (a + ·) (congrArg Subtype.val hy).symm⟩

/-- The semisimple part acts on a generalised eigenvector of the bracket by its eigenvalue. -/
theorem lie_semisimplePart {x v : PointDerivation k H} {a : k}
    (hv : v ∈ (LieAlgebra.ad k (PointDerivation k H) x).maxGenEigenspace a) :
    ⁅x.semisimplePart, v⁆ = a • v := by
  have h : FDComod.lieAction (adjointComodule k H) x = LieAlgebra.ad k (PointDerivation k H) x :=
    LinearMap.ext fun η ↦ lieAction_adjointComodule x η
  exact (lieAction_adjointComodule _ v).symm.trans
    (FDComod.lieAction_semisimplePart_apply (adjointComodule k H) x (h ▸ hv))

/-- The bracket with a semisimple part is semisimple. -/
theorem isSemisimple_ad_semisimplePart (x : PointDerivation k H) :
    (LieAlgebra.ad k (PointDerivation k H) x.semisimplePart).IsSemisimple :=
  Module.End.isSemisimple_of_top_le_iSup_eigenspace <|
    (Module.End.iSup_maxGenEigenspace_eq_top (LieAlgebra.ad k _ x)).ge.trans
      (iSup_mono fun _ _ hv ↦ Module.End.mem_eigenspace_iff.2 (lie_semisimplePart hv))

variable [LieAlgebra.IsKilling k (PointDerivation k H)]

/-- The nilpotent part is an eigenvector of eigenvalue `2` of a semisimple element that commutes
with the semisimple part. -/
theorem exists_lie_semisimplePart (x : PointDerivation k H) :
    ∃ h : PointDerivation k H, (LieAlgebra.ad k (PointDerivation k H) h).IsSemisimple ∧
      ⁅h, x.semisimplePart⁆ = 0 ∧
        ⁅h, x - x.semisimplePart⁆ = (2 : k) • (x - x.semisimplePart) := by
  set s := x.semisimplePart
  set n := x - s
  have hsx : ⁅s, x⁆ = 0 := (lie_semisimplePart (x := x) (a := 0)
    ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩)).trans (zero_smul k x)
  have hsn : ⁅s, n⁆ = 0 := by rw [lie_sub, hsx, lie_self, sub_zero]
  have hnil : IsNilpotent (LieAlgebra.ad k (PointDerivation k H) n) := by
    have h := Module.End.isNilpotent_sub_semisimplePart_of_finite _
      (Module.End.iSup_maxGenEigenspace_eq_top (LieAlgebra.ad k (PointDerivation k H) x))
    convert h using 1
    refine Module.End.ext_maxGenEigenspace (Module.End.iSup_maxGenEigenspace_eq_top
      (LieAlgebra.ad k (PointDerivation k H) x)) fun a v hv ↦ ?_
    rw [LinearMap.sub_apply, Module.End.semisimplePart_apply _ _ hv, LieAlgebra.ad_apply,
      sub_lie, lie_semisimplePart hv, LieAlgebra.ad_apply]
  obtain ⟨f₀, hf₀⟩ := LieModule.exists_lie_lie_eq_two_smul k (M := PointDerivation k H)
    (LieAlgebra.IsKilling.killingForm_nondegenerate k _) hnil
  -- the part of `f₀` that commutes with `s`
  have hS := isSemisimple_ad_semisimplePart x
  obtain ⟨f, z, hf, rfl⟩ := exists_eq_add_of_isSemisimple hS f₀
  rw [LieAlgebra.ad_apply] at hf hf₀
  have hcomm (y : PointDerivation k H) : ⁅s, ⁅⁅n, y⁆, n⁆⁆ = ⁅⁅n, ⁅s, y⁆⁆, n⁆ := by
    rw [leibniz_lie, hsn, lie_zero, add_zero, leibniz_lie, hsn, zero_lie, zero_add]
  have hf2 : ⁅⁅n, f⁆, n⁆ = (2 : k) • n := by
    have h1 : ⁅s, ⁅s, ⁅⁅n, z⁆, n⁆⁆⁆ = 0 := by
      have h := congrArg (LieAlgebra.ad k (PointDerivation k H) s) hf₀
      rwa [LieAlgebra.ad_apply, LieAlgebra.ad_apply, lie_add, add_lie, lie_add, hcomm, hf, lie_zero,
        zero_lie, zero_add, ← hcomm, lie_smul, hsn, smul_zero] at h
    have h2 : ⁅⁅n, z⁆, n⁆ ∈
        (LieAlgebra.ad k (PointDerivation k H) s).maxGenEigenspace 0 :=
      (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨2, by simpa [pow_two] using h1⟩
    rw [hS.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.mem_eigenspace_iff,
      zero_smul, LieAlgebra.ad_apply, hcomm] at h2
    rwa [lie_add, add_lie, h2, add_zero] at hf₀
  refine ⟨⁅n, f⁆.semisimplePart, isSemisimple_ad_semisimplePart _, ?_, lie_semisimplePart
    ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LieAlgebra.ad_apply, hf2]; simp⟩)⟩
  refine (lie_semisimplePart (x := ⁅n, f⁆) (a := 0)
    ((Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩)).trans (zero_smul k s)
  rw [zero_smul, sub_zero, pow_one, LieAlgebra.ad_apply, ← lie_skew, leibniz_lie, hsn, hf]
  simp

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type*} {Y : Type u} [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y}

omit [LieAlgebra.IsKilling k (PointDerivation k H)] in
/-- A point that normalises the torus carries an eigenvector of eigenvalue `2` of an element of its
Lie algebra into the positive root vectors. -/
theorem exists_adjoint_mem_rootSpan (F : RootDecomposition φ R) (b : R.Base)
    {y : PointDerivation k (AddMonoidAlgebra k X)}
    (hy : ∀ i, characterDifferential (R.root i) y = (2 * b.height i : k))
    {z : PointDerivation k (AddMonoidAlgebra k X)} {n : PointDerivation k H}
    (hn : ⁅PointDerivation.map φ z, n⁆ = (2 : k) • n) :
    ∃ g, (∀ x, lieAdjointRepresentation k H g (PointDerivation.map φ x) ∈
        LinearMap.range (PointDerivation.map φ).toLinearMap) ∧
      lieAdjointRepresentation k H g n ∈ F.rootSpan {i | b.IsPos i} := by
  obtain ⟨B, hB⟩ := F.exists_basis_rootForm_integral
  obtain ⟨⟨_, x, rfl⟩, N, hN, hN0, hpos⟩ := LieAlgebra.exists_integral_regular B
    (fun a ↦ F.rootForm ((Finite.equivFin ι).symm a)) F.isRootSpanned.ne_zero (fun a ↦ hB _)
    ⟨PointDerivation.map φ z, z, rfl⟩
  replace hN (i) : characterDifferential (R.root i) x = N (Finite.equivFin ι i) := by
    rw [← hN, Equiv.symm_apply_apply]
    exact (F.rootForm_map i x).symm
  obtain ⟨σ, hσ, hσx⟩ := F.exists_torusWeylGroup_pos
    (fun i ↦ ⟨2 * b.height i, mul_ne_zero two_ne_zero (b.height_ne_zero i), by
      rw [hy]; push_cast; rfl⟩) fun i ↦ ⟨_, hN0 _, hN i⟩
  obtain ⟨g, -, hg⟩ := exists_adjointRepresentation_of_mem_torusWeylGroup hσ
  refine ⟨g, fun x ↦ ⟨σ x, hg x⟩, ?_⟩
  obtain ⟨l, rfl⟩ := exists_torusVector_eq z
  rw [map_torusVector] at hn
  refine (Submodule.span_le.2 ?_ : F.rootSpan {i | l (R.root i) = 2} ≤
    (F.rootSpan {i | b.IsPos i}).comap (lieAdjointRepresentation k H g))
    (F.mem_rootSpan_of_lie_torusLie two_ne_zero hn)
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨m, hm⟩ := exists_torusVector_eq (σ x)
  have hi0 : 0 < N (Finite.equivFin ι i) := hpos _ (by
    rw [Equiv.symm_apply_apply]
    exact (F.rootForm_map i _).trans ((characterDifferential_torusVector _ l).trans hi))
  refine Submodule.span_mono (Set.image_mono fun j hj ↦ ?_)
    (F.mem_rootSpan_of_lie_torusLie (l := m) (a := N (Finite.equivFin ι i))
      (Int.cast_ne_zero.2 hi0.ne') ?_)
  · obtain ⟨c, hc, hcy⟩ := hσx j ⟨_, hi0, by
      rw [← hm, characterDifferential_torusVector]; exact hj⟩
    rw [hy] at hcy
    have : 2 * b.height j = c := by exact_mod_cast hcy
    exact b.isPos_iff.2 (by omega)
  · rw [← map_torusVector, hm, hg, lieAdjointRepresentation_apply, lieAdjointRepresentation_apply,
      ← PointDerivation.adjoint_bracket, F.lie_map_rootVec, hN, map_smul]

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Every element is conjugate into the Borel subalgebra of a base.** -/
theorem exists_adjoint_mem_borelSubalgebra (F : RootDecomposition φ R) (b : R.Base)
    {y : PointDerivation k (AddMonoidAlgebra k X)}
    (hy : ∀ i, characterDifferential (R.root i) y = (2 * b.height i : k))
    (x : PointDerivation k H) : ∃ g, lieAdjointRepresentation k H g x ∈ F.borelSubalgebra b := by
  have hH : IsReductive k H := isReductive_of_isSemisimple
  obtain ⟨h, hh, hhs, hhn⟩ := exists_lie_semisimplePart x
  set s := x.semisimplePart
  -- the semisimple part and `h` lie in the Lie algebra of a torus
  have htoral : PointDerivation.IsToral (Submodule.span k {s, h}) := by
    have hsh : ⁅s, h⁆ = 0 := by rw [← lie_skew, hhs, neg_zero]
    refine ⟨fun ξ hξ η hη ↦ ?_, fun ξ hξ ↦ ?_⟩
    · obtain ⟨a, c, rfl⟩ := Submodule.mem_span_pair.1 hξ
      obtain ⟨a', c', rfl⟩ := Submodule.mem_span_pair.1 hη
      simp [hhs, hsh]
    · obtain ⟨a, c, rfl⟩ := Submodule.mem_span_pair.1 hξ
      refine semisimplePart_eq_of_isSemisimple_ad ?_
      rw [map_add, map_smul, map_smul]
      refine (Module.End.IsSemisimple_smul a (isSemisimple_ad_semisimplePart x)).add_of_commute
        (Commute.smul_left (Commute.smul_right (sub_eq_zero.1 ?_) c) a)
        (Module.End.IsSemisimple_smul c hh)
      rw [← Ring.lie_def, ← LieHom.map_lie, hsh, map_zero]
  obtain ⟨X', _, _, _, φ', hφ', hmax, hle⟩ := htoral.exists_minimal_isTorus_ker
  obtain ⟨ι', _, R', -, _, ⟨F'⟩⟩ := hH.exists_rootDecomposition hφ' fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ' hmax hξ
  have hρ (g : WithConv (H →ₐ[k] k)) (x y : PointDerivation k H) :
      lieAdjointRepresentation k H g ⁅x, y⁆ =
        ⁅lieAdjointRepresentation k H g x, lieAdjointRepresentation k H g y⁆ :=
    PointDerivation.adjoint_bracket g.ofConv x y
  obtain ⟨g, hg⟩ := F'.isRootSpanned.exists_map_eq (ρ := lieAdjointRepresentation k H)
    hasExponentials_adjointRepresentation hρ F.isRootSpanned
  obtain ⟨z, hz⟩ := hg h (hle (Submodule.subset_span (by simp)))
  obtain ⟨w, hw⟩ := hg s (hle (Submodule.subset_span (by simp)))
  obtain ⟨g', hg', hg'n⟩ := exists_adjoint_mem_rootSpan F b hy (z := z)
    (n := lieAdjointRepresentation k H g (x - s)) (by
      rw [show PointDerivation.map φ z = _ from hz, ← hρ, hhn, map_smul])
  refine ⟨g' * g, ?_⟩
  rw [map_mul, Module.End.mul_apply, ← add_sub_cancel s x, map_add, map_add]
  refine Submodule.add_mem_sup ?_ hg'n
  rw [range_torusLieHom, ← show PointDerivation.map φ w = _ from hw]
  exact hg' w

end StatementNotions
