/-
The trivial representation of a quantum affine algebra is the one of a bialgebra.
-/
import Canon.Lemmas.QuantumAffine.DrinfeldJimboGeneration
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.QuantumGroup.QuantumAffineRestriction
import Canon.RingTheory.HopfAlgebra.TrivialRep
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# The trivial representation of a quantum affine algebra

`QuantumGroup.QuantumAffine.trivialEnd` is the representation of the quantum affine algebra, in
Drinfeld's new realisation, on `ℂ` in which the `x^±_{i,r}` and `h_{i,r}` act as `0` and the `k_i`
and `c^{1/2}` as `1`.  It is the official trivial representation `Bialgebra.trivialRep`, by which an
element acts as multiplication by its counit:

* on the finite quantum group `U_q(𝔤)`, a Hopf algebra that maps to the quantum affine algebra;
* for `q` not a root of unity, on the quantum affine algebra itself, for every structure of a
  bialgebra in which the `k_i` and `c^{1/2}` are group-like.

Its isomorphic copies are the official trivial modules `QuantumGroup.QuantumAffine.IsTrivialModule`.

## Main results

* `Published3.Links.AffineTrivialRep.trivialEnd_ofFinite`: the finite quantum group.
* `Published3.Links.AffineTrivialRep.trivialEnd_eq_trivialRep`: the quantum affine algebra.
* `Published3.Links.AffineTrivialRep.isTrivialModule_iff`: the trivial modules.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published3.Links.AffineTrivialRep

variable {I : Type} (C : CartanDatum I) (q : ℂˣ)

/-- The values of the trivial representation on the generators. -/
theorem trivialHom_gen (g : Gen I) : trivialHom C q (mk C q (FreeAlgebra.ι ℂ g)) = trivialGen g := by
  rw [trivialHom, lift_mk, FreeAlgebra.lift_ι_apply]

/-- The monomials in the `k_i^{±1}` act as `1` in the trivial representation. -/
theorem trivialHom_kMonomial (μ : I →₀ ℤ) :
    trivialHom C q (kMonomial C q μ : QuantumAffine C q) = 1 := by
  suffices h : Units.map (trivialHom C q : QuantumAffine C q →* ℂ) (kMonomial C q μ) = 1 from
    congrArg Units.val h
  induction μ using Finsupp.induction_linear with
  | zero => rw [kMonomial_zero, map_one]
  | add μ ν hμ hν => rw [kMonomial_add, map_mul, hμ, hν, mul_one]
  | single i n =>
    rw [kMonomial_single, map_zpow, show Units.map (trivialHom C q : QuantumAffine C q →* ℂ)
      (kUnit C q i) = 1 from Units.ext (trivialHom_gen C q (.inr (.inr (.inl (1, i))))), one_zpow]

/-- **Restriction to `U_q(𝔤)`**: restricted to the finite quantum group, a Hopf algebra, the trivial
representation of the quantum affine algebra is the official one. -/
theorem trivialEnd_ofFinite (u : Uq ℂ q (RootDatum.rootLattice C)) (z : ℂ) :
    trivialEnd C q (ofFinite C q u) z =
      Bialgebra.trivialRep ℂ (Uq ℂ q (RootDatum.rootLattice C)) u * z := by
  have h : (trivialHom C q).comp (ofFinite C q) = Uq.counit ℂ q (RootDatum.rootLattice C) := by
    refine Uq.hom_ext (fun i => ?_) (fun i => ?_) fun μ => ?_
    · rw [Uq.counit_E, AlgHom.comp_apply, ofFinite_E_eq]
      exact trivialHom_gen C q (.inl (1, i, 0))
    · rw [Uq.counit_F, AlgHom.comp_apply, ofFinite_F_eq]
      exact trivialHom_gen C q (.inl (-1, i, 0))
    · rw [Uq.counit_K, AlgHom.comp_apply, ofFinite_K_eq]
      exact trivialHom_kMonomial C q μ
  exact congrArg (· * z) (DFunLike.congr_fun h u)

variable {C q}

/-- An algebra map out of the quantum affine algebra that takes `c^{1/2}` to `1` is determined by
its values on the `k_i` and the `x^±_{i,r}`, for `q` not a root of unity. -/
theorem algHom_eq_of_k_of_x {A : Type*} [Ring A] [Algebra ℂ A] {f g : QuantumAffine C q →ₐ[ℂ] A}
    (hq : ¬ IsOfFinOrder q) (hf : f (cHalf C q 1) = 1) (hg : g (cHalf C q 1) = 1)
    (hk : ∀ i, f (k C q 1 i) = g (k C q 1 i)) (hx : ∀ s i r, f (x C q s i r) = g (x C q s i r)) :
    f = g := by
  have hk' (s : ℤˣ) (i : I) : f (k C q s i) = g (k C q s i) := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact hk i
    · exact congrArg Units.val (inv_inj.2 (Units.ext (hk i) :
        Units.map (f : QuantumAffine C q →* A) (kUnit C q i) =
          Units.map (g : QuantumAffine C q →* A) (kUnit C q i)))
  have hc (s : ℤˣ) : f (cHalf C q s) = g (cHalf C q s) := by
    have h (n : ℤ) : f (cHalfPow C q n) = g (cHalfPow C q n) :=
      (map_cHalfPow hf n).trans (map_cHalfPow hg n).symm
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact hf.trans hg.symm
    · simpa [cHalfPow, freeCPow, cHalf] using h (-1)
  let S : Subalgebra ℂ (A × A) := AlgHom.equalizer (AlgHom.fst ℂ A A) (AlgHom.snd ℂ A A)
  refine algHom_ext fun a => ?_
  rcases a with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
  · exact hx s i r
  · exact map_h_mem (π := f.prod g) (S := S) (Prod.ext hf hg)
      (fun i h => hq (h.of_pow (C.d_pos i).ne')) hk' hx i r
  · exact hk' s i
  · exact hc s

/-- For `q` not a root of unity the trivial representation is the only character of the quantum
affine algebra that takes the `k_i` and `c^{1/2}` to `1`. -/
theorem eq_trivialHom {χ : QuantumAffine C q →ₐ[ℂ] ℂ} (hq : ¬ IsOfFinOrder q)
    (hk : ∀ i, χ (k C q 1 i) = 1) (hc : χ (cHalf C q 1) = 1) : χ = trivialHom C q := by
  refine algHom_eq_of_k_of_x hq hc (trivialHom_gen C q (.inr (.inr (.inr 1))))
    (fun i => (hk i).trans (trivialHom_gen C q (.inr (.inr (.inl (1, i))))).symm) fun s i r => ?_
  refine Eq.trans ?_ (trivialHom_gen C q (.inl (s, i, r))).symm
  have h := congrArg χ (k_mul_x (C := C) (q := q) s i i r)
  rw [map_smul, map_mul, map_mul, hk, one_mul, mul_one, smul_eq_mul, C.cartan_diag] at h
  by_contra hne
  have h1 : (qPow C q i ^ ((s : ℤ) * 2) : ℂˣ) = 1 :=
    Units.ext (mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm))
  refine hq (IsOfFinOrder.of_pow (n := C.d i) (isOfFinOrder_iff_zpow_eq_one.2
    ⟨(s : ℤ) * 2, mul_ne_zero s.ne_zero two_ne_zero, h1⟩) (C.d_pos i).ne')

/-- **The quantum affine algebra as a bialgebra**: for `q` not a root of unity, the trivial
representation of the quantum affine algebra is the official one, that is multiplication by the
counit, for every structure of a bialgebra in which the `k_i` and `c^{1/2}` are group-like.  The
structure is given as an isomorphism `φ` with a bialgebra `B`; any algebra map will do. -/
theorem trivialEnd_eq_trivialRep {B : Type*} [Ring B] [Bialgebra ℂ B]
    (φ : QuantumAffine C q →ₐ[ℂ] B) (hq : ¬ IsOfFinOrder q)
    (hk : ∀ i, IsGroupLikeElem ℂ (φ (k C q 1 i))) (hc : IsGroupLikeElem ℂ (φ (cHalf C q 1)))
    (u : QuantumAffine C q) (z : ℂ) :
    trivialEnd C q u z = Bialgebra.trivialRep ℂ B (φ u) * z := by
  have h : (Bialgebra.trivialRep ℂ B).comp φ = trivialHom C q :=
    eq_trivialHom hq (fun i => (hk i).counit_eq_one) hc.counit_eq_one
  exact congrArg (· * z) (DFunLike.congr_fun h u).symm

/-- An element of the quantum affine algebra acts on the module of the trivial representation as
multiplication by its value under `trivialHom`. -/
theorem smul_repModule (u : QuantumAffine C q) (z : RepModule (trivialEnd C q)) :
    u • z = trivialHom C q u • z :=
  rfl

/-- **The trivial modules**: for `q` not a root of unity, the official trivial modules of the
quantum affine algebra are the isomorphic copies of the representation `trivialEnd`. -/
theorem isTrivialModule_iff (hq : ¬ IsOfFinOrder q) (V : TypeOneModule C q) :
    IsTrivialModule C q V ↔ Nonempty (V ≃ₗ[QuantumAffine C q] RepModule (trivialEnd C q)) := by
  constructor
  · rintro ⟨hV, h⟩
    have hact : Algebra.lsmul ℂ ℂ V = trivialEndOn C q V := by
      refine algHom_eq_of_k_of_x hq (LinearMap.ext V.typeOne.1) ?_ (fun i => ?_) fun s i r => ?_
      · exact (congrArg (algebraMap ℂ (Module.End ℂ V))
          (trivialHom_gen C q (.inr (.inr (.inr 1))))).trans (map_one _)
      · exact (LinearMap.ext fun v => (h v i).1 : _ = (1 : Module.End ℂ V)).trans
          ((congrArg (algebraMap ℂ (Module.End ℂ V))
            (trivialHom_gen C q (.inr (.inr (.inl (1, i)))))).trans (map_one _)).symm
      · exact (LinearMap.ext fun v => (h v i).2 s r : _ = (0 : Module.End ℂ V)).trans
          ((congrArg (algebraMap ℂ (Module.End ℂ V))
            (trivialHom_gen C q (.inl (s, i, r)))).trans (map_zero _)).symm
    let e : V ≃ₗ[ℂ] RepModule (trivialEnd C q) :=
      (LinearEquiv.ofFinrankEq V ℂ (hV.trans (Module.finrank_self ℂ).symm)).trans
        (RepModule.of (trivialEnd C q))
    exact ⟨{ e with
      map_smul' := fun u v => (congrArg e (LinearMap.congr_fun (DFunLike.congr_fun hact u) v)).trans
        (map_smul e _ v) }⟩
  · rintro ⟨e⟩
    have hv (u : QuantumAffine C q) (v : V) : u • v = trivialHom C q u • v :=
      e.injective ((map_smul e u v).trans (map_smul (e.restrictScalars ℂ) _ v).symm)
    refine ⟨(e.restrictScalars ℂ).finrank_eq.trans (Module.finrank_self ℂ), fun v i => ⟨?_, ?_⟩⟩
    · rw [hv, show trivialHom C q (k C q 1 i) = 1 from
        trivialHom_gen C q (.inr (.inr (.inl (1, i)))), one_smul]
    · intro s r
      rw [hv, show trivialHom C q (x C q s i r) = 0 from trivialHom_gen C q (.inl (s, i, r)),
        zero_smul]

end Published3.Links.AffineTrivialRep
