/-
Part of the Canon library: the singular knot filtration of the algebra of knots.
-/
import Canon.Vassiliev.SingularFiltration
import Canon.Lemmas.Vassiliev.Tautological
import Canon.Lemmas.Vassiliev.TrefoilOrderTwo
import Canon.Lemmas.Vassiliev.KnotDegreeTwo

/-!
# The singular knot filtration

The facts about `Vassiliev.singularKnotFiltration` that are used to build on it.

* `Vassiliev.singularKnotFiltration_zero`, `Vassiliev.singularKnotFiltration_antitone`: the
  filtration starts with the whole algebra of knots and descends.
* `Vassiliev.singularKnotFiltration_succ_le_ker_iff`: an additive function on the algebra of knots
  vanishes on `𝒦_{n+1}` exactly when its restriction to knots is a Vassiliev invariant of order at
  most `n`.
* `Vassiliev.tautological_sub_mem_singularKnotFiltration_succ`: two singular knots with `n` double
  points and the same chord diagram differ by an element of `𝒦_{n+1}`.
* `Vassiliev.singularKnotFiltration_one_eq_ker`, `Vassiliev.singularKnotFiltration_one_eq_two`,
  `Vassiliev.of_leftTrefoil_sub_of_unknot_notMem_singularKnotFiltration_three`: the first terms,
  `ℤ𝒦 = 𝒦_0 ⊋ 𝒦_1 = 𝒦_2 ⊋ 𝒦_3`, where `𝒦_1` consists of the elements whose coefficients add up to
  zero.
-/

open scoped Manifold

namespace Vassiliev

open Knot Knot.MarkedSingularLink

variable {A : Type*} [AddCommGroup A] {n : ℕ}

/-- The tautological value of a singular knot with `n` double points lies in `𝒦_n`. -/
theorem tautological_mem_singularKnotFiltration
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n) :
    tautological K ∈ singularKnotFiltration n :=
  Submodule.subset_span ⟨K, rfl⟩

/-- The tautological value of a singular knot without double points is a knot type. -/
theorem exists_tautological_eq_of
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 0) :
    ∃ T : KnotType, tautological K = KnotAlgebra.of T := by
  obtain ⟨T, hT⟩ := exists_isPositiveResolution K
  refine ⟨(T default).knotType, ?_⟩
  rw [tautological_eq_sum hT, Fintype.sum_unique, Finset.card_eq_zero.2 (by simp), pow_zero,
    one_smul]
  exact congrArg (fun ε => KnotAlgebra.of (T ε).knotType) (Subsingleton.elim _ _)

/-- The singular knot filtration starts with the whole algebra of knots. -/
theorem singularKnotFiltration_zero : singularKnotFiltration 0 = ⊤ := by
  rw [eq_top_iff, ← KnotAlgebra.span_range_of]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨T, rfl⟩
  obtain ⟨L, rfl⟩ := Link.knotType_surjective T
  rw [← tautological_ofLink L]
  exact tautological_mem_singularKnotFiltration _

/-- Each term of the singular knot filtration contains the next. -/
theorem singularKnotFiltration_succ_le (n : ℕ) :
    singularKnotFiltration (n + 1) ≤ singularKnotFiltration n := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨K, rfl⟩
  obtain ⟨Kp, Kn, h⟩ := exists_tautological_eq_sub K
  show tautological K ∈ singularKnotFiltration n
  rw [h]
  exact Submodule.sub_mem _ (tautological_mem_singularKnotFiltration Kp)
    (tautological_mem_singularKnotFiltration Kn)

/-- The singular knot filtration descends. -/
theorem singularKnotFiltration_antitone : Antitone singularKnotFiltration :=
  antitone_nat_of_succ_le singularKnotFiltration_succ_le

/-- An additive function on the algebra of knots vanishes on `𝒦_{n+1}` exactly when its restriction
to knots is a Vassiliev invariant of order at most `n`. -/
theorem singularKnotFiltration_succ_le_ker_iff (n : ℕ) (φ : KnotAlgebra →ₗ[ℤ] A) :
    singularKnotFiltration (n + 1) ≤ LinearMap.ker φ ↔
      Link.IsVassilievOfOrderLE n
        fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
          φ (KnotAlgebra.of L.knotType) := by
  set v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → A :=
    Quot.lift (fun L => φ (KnotAlgebra.of L.knotType)) fun _ _ h => by rw [h.knotType_eq] with hv
  have hφ : ∀ {k : ℕ}
      (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
      φ (tautological K) = skeinExtension v K :=
    fun K => map_tautological φ.toAddMonoidHom v (fun L => rfl) K
  rw [show (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
      φ (KnotAlgebra.of L.knotType)) = fun L => v (Quot.mk _ L) from rfl,
    isVassilievOfOrderLE_iff_skeinExtension n v]
  constructor
  · intro h k K hk
    rw [← hφ]
    exact h (singularKnotFiltration_antitone (Nat.succ_le_of_lt hk)
      (tautological_mem_singularKnotFiltration K))
  · intro h
    refine Submodule.span_le.2 ?_
    rintro _ ⟨K, rfl⟩
    show φ (tautological K) = 0
    rw [hφ]
    exact h _ K n.lt_succ_self

/-- Two singular knots with `n` double points and the same chord diagram have tautological values
that differ by an element of `𝒦_{n+1}`. -/
theorem tautological_sub_mem_singularKnotFiltration_succ
    {K K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 n}
    (h : K.chordDiagram = K'.chordDiagram) :
    tautological K - tautological K' ∈ singularKnotFiltration (n + 1) := by
  set q := (singularKnotFiltration (n + 1)).mkQ with hq
  have hord := (singularKnotFiltration_succ_le_ker_iff n q).1 (by rw [hq, Submodule.ker_mkQ])
  set v : Quot (Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → KnotAlgebra ⧸ singularKnotFiltration (n + 1) :=
    Quot.lift (fun L => q (KnotAlgebra.of L.knotType)) fun _ _ h => by rw [h.knotType_eq] with hv
  have hqv : ∀ {k : ℕ}
      (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
      q (tautological K) = skeinExtension v K :=
    fun K => map_tautological q.toAddMonoidHom v (fun L => rfl) K
  have e := skeinExtension_eq_of_chordDiagram_eq v
    ((isVassilievOfOrderLE_iff_skeinExtension n v).1 hord) h
  rw [← hqv, ← hqv] at e
  exact (Submodule.Quotient.eq _).1 e

/-- An additive function on the algebra of knots that is one on every knot type vanishes on
`𝒦_{n+1}`. -/
theorem map_eq_zero_of_mem_singularKnotFiltration_succ (φ : KnotAlgebra →ₗ[ℤ] ℤ)
    (h : ∀ K, φ (KnotAlgebra.of K) = 1) :
    singularKnotFiltration (n + 1) ≤ LinearMap.ker φ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨K, rfl⟩
  have e : φ (tautological K) = skeinExtension (fun _ => (1 : ℤ)) K :=
    map_tautological φ.toAddMonoidHom (fun _ => 1) (fun L => h _) K
  show φ (tautological K) = 0
  rw [e]
  exact Cube.sum_const_eq_zero (1 : ℤ)

/-- No knot type lies in `𝒦_{n+1}`. -/
theorem of_notMem_singularKnotFiltration_succ (n : ℕ) (K : KnotType) :
    KnotAlgebra.of K ∉ singularKnotFiltration (n + 1) := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_of_knotType (A := ℤ) fun _ => 1
  intro h
  have h0 := map_eq_zero_of_mem_singularKnotFiltration_succ φ hφ h
  rw [LinearMap.mem_ker, hφ] at h0
  exact one_ne_zero h0

/-- The difference of two knot types lies in `𝒦_2`. -/
theorem of_sub_of_mem_singularKnotFiltration_two (K K' : KnotType) :
    KnotAlgebra.of K - KnotAlgebra.of K' ∈ singularKnotFiltration 2 := by
  obtain ⟨L, rfl⟩ := Link.knotType_surjective K
  obtain ⟨L', rfl⟩ := Link.knotType_surjective K'
  have h1 := (singularKnotFiltration_succ_le_ker_iff 1 (singularKnotFiltration 2).mkQ).1
    (by rw [Submodule.ker_mkQ])
  have h0 := isVassilievOfOrderLE_zero_of_one h1
  exact (Submodule.Quotient.eq _).1
    ((h0.apply_eq_unlink_of_zero L).trans (h0.apply_eq_unlink_of_zero L').symm)

/-- The terms `𝒦_1` and `𝒦_2` of the singular knot filtration coincide. -/
theorem singularKnotFiltration_one_eq_two :
    singularKnotFiltration 1 = singularKnotFiltration 2 := by
  refine le_antisymm (Submodule.span_le.2 ?_) (singularKnotFiltration_succ_le 1)
  rintro _ ⟨K, rfl⟩
  obtain ⟨Kp, Kn, h⟩ := exists_tautological_eq_sub K
  obtain ⟨Tp, hp⟩ := exists_tautological_eq_of Kp
  obtain ⟨Tn, hn⟩ := exists_tautological_eq_of Kn
  show tautological K ∈ singularKnotFiltration 2
  rw [h, hp, hn]
  exact of_sub_of_mem_singularKnotFiltration_two Tp Tn

/-- The term `𝒦_1` consists of the elements of the algebra of knots whose coefficients add up to
zero: it is the kernel of every additive function that is one on every knot type. -/
theorem singularKnotFiltration_one_eq_ker (φ : KnotAlgebra →ₗ[ℤ] ℤ)
    (h : ∀ K, φ (KnotAlgebra.of K) = 1) : singularKnotFiltration 1 = LinearMap.ker φ := by
  refine le_antisymm (map_eq_zero_of_mem_singularKnotFiltration_succ φ h) fun x hx => ?_
  set q := (singularKnotFiltration 1).mkQ with hq
  have e : q = φ.smulRight (q (KnotAlgebra.of KnotType.unknot)) := by
    refine LinearMap.ext_on KnotAlgebra.span_range_of ?_
    rintro _ ⟨K, rfl⟩
    rw [LinearMap.smulRight_apply, h, one_smul]
    exact (Submodule.Quotient.eq _).2 (singularKnotFiltration_succ_le 1
      (of_sub_of_mem_singularKnotFiltration_two K KnotType.unknot))
  have hx0 : q x = 0 := by
    rw [e, LinearMap.smulRight_apply, LinearMap.mem_ker.1 hx, zero_smul]
  exact (Submodule.Quotient.mk_eq_zero _).1 hx0

/-- The left trefoil minus the trivial knot lies in `𝒦_2`. -/
theorem of_leftTrefoil_sub_of_unknot_mem_singularKnotFiltration_two :
    KnotAlgebra.of leftTrefoil.knotType - KnotAlgebra.of unknot.knotType ∈
      singularKnotFiltration 2 := by
  rw [← tautological_trefoilUnfoldSingular]
  exact tautological_mem_singularKnotFiltration _

/-- The left trefoil minus the trivial knot does not lie in `𝒦_3`. -/
theorem of_leftTrefoil_sub_of_unknot_notMem_singularKnotFiltration_three :
    KnotAlgebra.of leftTrefoil.knotType - KnotAlgebra.of unknot.knotType ∉
      singularKnotFiltration 3 := by
  obtain ⟨v, hv, hne⟩ := exists_isVassilievOfOrderLE_two_apply_leftTrefoil_ne
  obtain ⟨φ, hφ⟩ := exists_linearMap_of_quot (Quot.lift v fun a b h => hv.1 a b h)
  have hker : singularKnotFiltration 3 ≤ LinearMap.ker φ := by
    refine (singularKnotFiltration_succ_le_ker_iff 2 φ).2 ?_
    rw [show (fun L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
      φ (KnotAlgebra.of L.knotType)) = v from funext hφ]
    exact hv
  intro h
  have h0 := hker h
  rw [LinearMap.mem_ker, map_sub, hφ, hφ, sub_eq_zero] at h0
  exact hne h0

end Vassiliev
