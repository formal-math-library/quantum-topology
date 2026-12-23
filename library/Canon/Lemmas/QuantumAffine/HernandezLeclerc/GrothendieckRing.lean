/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.ClusterType
import Canon.Lemmas.Cluster.Bipartite.GeneratingSubring
import Canon.Lemmas.Cluster.Bipartite.Irreducible
import Canon.Lemmas.Cluster.FiniteType.Counterpart
import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Canon.Lemmas.Cluster.SemifieldSeed.MutationSystem
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.FundamentalRing
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.TSystem
import Canon.Lemmas.QuantumAffine.QCharacterInjective
import Canon.Lemmas.QuantumAffine.TensorCharacter
import Canon.Lemmas.QuantumAffine.TrivialModule
import Canon.Lemmas.RootSystem.RealForm
import Canon.QuantumGroup.HernandezLeclerc.MonoidalCategorification

/-!
# The Grothendieck ring of `C_1` is a cluster algebra

The q-character identifies the Grothendieck ring of `C_1` with the ring of polynomials in its `2n`
fundamental characters, and the cluster algebra is the ring of polynomials in the cluster and the
new variables of its neighbours.  The T-system identifies the frozen variables.

## Main statements

* `QuantumGroup.QuantumAffine.exists_classRingIso_neighbours_of_exists_isTensorProduct`,
  `QuantumGroup.QuantumAffine.exists_classRingIso_categoryC_one_of_exists_isTensorProduct`.
-/

noncomputable section

open Cluster MvPolynomial SkewSymmetrizableSeed

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}

/-- The Cartan matrix of a symmetric datum is symmetric. -/
theorem cartan_comm_of_isSymmetric (hd : C.IsSymmetric) (i j : Fin n) :
    C.cartan i j = C.cartan j i := by
  have := C.symm i j
  rwa [hd i, hd j, Nat.cast_one, one_mul, one_mul] at this

/-- A height is `0` or `1`. -/
theorem bipartiteHeight_eq_zero_or_one (i : Fin n) :
    bipartiteHeight I₀ i = 0 ∨ bipartiteHeight I₀ i = 1 := by
  rw [bipartiteHeight]
  split_ifs <;> simp

/-- Adjacent vertices have heights adding up to one. -/
theorem bipartiteHeight_add_of_cartan_neg
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) {i j : Fin n} (h : C.cartan i j < 0) :
    bipartiteHeight I₀ i + bipartiteHeight I₀ j = 1 := by
  have := hI₀ i j h
  rw [bipartiteHeight, bipartiteHeight]
  by_cases hi : i ∈ I₀
  · simp [hi, this.1 hi]
  · have hj : j ∈ I₀ := by_contra fun hj => hi (this.2 hj)
    simp [hi, hj]

/-- The Cartan counterpart of the principal part is the Cartan matrix. -/
theorem cartanCounterpart_hernandezLeclercMatrix (hC : C.IsFiniteType) (hd : C.IsSymmetric) :
    (Matrix.of fun i j => (-hernandezLeclercMatrix C.cartan I₀) (Fin.castAdd n i)
      (mutableEquiv n j)).cartanCounterpart = C.cartan := by
  ext i j
  simp only [Matrix.cartanCounterpart, Matrix.of_apply, hernandezLeclercMatrix,
    mutableVertex_mutableEquiv]
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl, C.cartan_diag]
  · rw [if_neg hij]
    have h1 := neg_one_le_cartan_of_isSymmetric hC hd hij
    have h2 := C.cartan_nonpos i j hij
    by_cases h : C.cartan i j < 0 <;> by_cases hi : i ∈ I₀ <;> simp [h, hi] <;> omega

/-- The Cartan matrix is a Cartan matrix of finite type. -/
theorem isFiniteTypeCartan_of_isSymmetric (hC : C.IsFiniteType) (hd : C.IsSymmetric) :
    C.cartan.IsFiniteTypeCartan := by
  refine ⟨⟨C.cartan_diag, C.cartan_nonpos, fun i j => by rw [cartan_comm_of_isSymmetric hd i j]⟩,
    fun s => minors_pos_of_posDef (d := fun _ => (1 : ℤ)) (fun _ => Int.one_pos) ?_ s⟩
  have hdet : ((Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hC.det_pairing_ne_zero
  have h := hC.posSemidef_pairing.posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  rwa [show Matrix.diagonal (fun _ => (1 : ℤ)) * C.cartan = Matrix.of C.pairing from
    Matrix.ext fun i j => by simp [CartanDatum.pairing, hd i]]

/-- The cluster algebra has finitely many cluster variables. -/
theorem finite_clusterVariables_hernandezLeclercMatrix (hC : C.IsFiniteType) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) :
    (clusterVariables ((indeterminates (n := n)),
      (-hernandezLeclercMatrix C.cartan I₀))).Finite := by
  obtain ⟨S, f, hS, hf⟩ := exists_isCoefficientImage ((-hernandezLeclercMatrix C.cartan I₀))
    ⟨fun _ => 1, fun _ => Int.one_pos, fun i j => by
      simpa using hernandezLeclercMatrix_skew (cartan_comm_of_isSymmetric hd) hI₀ i j⟩
  have hB : S.B = Matrix.of fun i j =>
      (-hernandezLeclercMatrix C.cartan I₀) (Fin.castAdd n i) (mutableEquiv n j) :=
    Matrix.ext fun i j => (hS.principal i j).symm
  have hfin : S.clusterVariables.Finite :=
      SemifieldSeed.finite_clusterVariables_of_finite_reachable
      (SemifieldSeed.finite_setOf_reachable S (by
    rw [hB, cartanCounterpart_hernandezLeclercMatrix hC hd]
    exact isFiniteTypeCartan_of_isSymmetric hC hd))
  refine ((hfin.image f).union (Set.finite_range fun s : Fin n =>
    indeterminates (Fin.natAdd n s))).subset ?_
  rintro z ⟨T, hT, u, rfl⟩
  obtain ⟨S', hS', hT'⟩ :=
    hS.exists_of_reachable hf (fun s => indeterminates_ne_zero (Fin.natAdd n s)) hT
  induction u using Fin.addCases with
  | left i => exact Or.inl ⟨S'.x i, Set.mem_biUnion hS' ⟨i, rfl⟩, (hT'.cluster i).symm⟩
  | right s => exact Or.inr ⟨s, (hT'.frozen s).symm⟩

/-- A negative entry of the Cartan matrix is `-1`. -/
theorem cartan_eq_neg_one_of_neg (hC : C.IsFiniteType) (hd : C.IsSymmetric) (i j : Fin n)
    (h : C.cartan i j < 0) : C.cartan i j = -1 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [C.cartan_diag] at h
    omega
  · have := neg_one_le_cartan_of_isSymmetric hC hd hij
    omega

/-- A skew-symmetric matrix on the indeterminates with finitely many cluster variables and the
Cartan matrix as counterpart has the type of the Cartan matrix. -/
theorem hasFiniteClusterType_of_cartanCounterpart {B : Matrix (Fin (n + n)) (mutableLabels n) ℤ}
    (hC : C.IsFiniteType) (hd : C.IsSymmetric)
    (hB : ∀ i j, B (Fin.castAdd n i) (mutableEquiv n j) =
      -B (Fin.castAdd n j) (mutableEquiv n i))
    (hfinite : (clusterVariables ((indeterminates (n := n)), B)).Finite)
    (hA : (Matrix.of fun i j =>
      B (Fin.castAdd n i) (mutableEquiv n j)).cartanCounterpart = C.cartan) :
    HasFiniteClusterType ((indeterminates (n := n)), B) C.cartan := by
  have key : ∀ alg : Algebra ℤ (DoubledField n),
      @AlgebraicIndependent _ ℤ (DoubledField n) (indeterminates (n := n)) _ _ alg := fun alg => by
    have h := algebraicIndependent_int_of_labelledReachable (T := (indeterminates (n := n), B))
      ⟨fun _ => 1, fun _ => Int.one_pos, fun i j =>
          by simpa using hB i j⟩ Relation.ReflTransGen.refl
    convert h
    exact Subsingleton.elim _ _
  refine ⟨key _,
    ⟨fun _ => 1, fun _ => Int.one_pos, fun a b => ?_⟩, isFiniteTypeCartan_of_isSymmetric hC hd,
    hfinite, _, Relation.ReflTransGen.refl, (mutableEquiv n).symm, Matrix.ext fun i j => ?_⟩
  · obtain ⟨i, rfl⟩ := (mutableEquiv n).surjective a
    obtain ⟨j, rfl⟩ := (mutableEquiv n).surjective b
    simpa [Cluster.principalPart] using hB i j
  · rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    conv_rhs => rw [← hA]
    simp only [Matrix.cartanCounterpart, Matrix.of_apply, Cluster.principalPart,
      Matrix.submatrix_apply, id_eq]
    exact if_congr (mutableEquiv n).injective.eq_iff rfl rfl

/-- The Grothendieck ring of `C_1` is the cluster algebra, given the tensor products of type 1
modules, and the exchanged variables at the initial seed go to the other fundamental modules. -/
theorem exists_classRingIso_neighbours_of_exists_isTensorProduct (hfin : C.IsFiniteType)
    (hsimple : C.IsIndecomposable) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    (htensor : ∀ V W : TypeOneModule C q, ∃ T, IsTensorProduct C q V W T) :
    let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
      algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)
    let S := (x, (-hernandezLeclercMatrix C.cartan I₀))
    let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
    (∀ (N M P : TypeOneModule C q) (f : N →ₗ[QuantumAffine C q] M)
      (g : M →ₗ[QuantumAffine C q] P), Function.Injective f → Function.Surjective g →
        Function.Exact f g → (mem M ↔ mem N ∧ mem P)) ∧
    HasFiniteClusterType S C.cartan ∧
    ∃ Φ : clusterSubring S →+ RepGroup C q, IsClassRingIso C q mem Φ ∧
      ∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        (∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ (3 * bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = neighbourVariable C.cartan i ∧
            Φ a = RepGroup.of C q V := by
  classical
  intro x S mem
  set ξ := bipartiteHeight I₀ with hξdef
  have hξ : ∀ i, ξ i = 0 ∨ ξ i = 1 := bipartiteHeight_eq_zero_or_one
  have hadd : ∀ {i j}, C.cartan i j < 0 → ξ i + ξ j = 1 :=
    fun h => bipartiteHeight_add_of_cartan_neg hI₀ h
  have hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j := fun i j =>
    neg_one_le_cartan_of_isSymmetric hfin hd
  have hkey : ∀ m y : Fin n × ℂˣ →₀ ℤ, (∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ 1) →
      y ∈ lowerCone C q → (∀ x, 0 ≤ (m + y) x) →
        ∀ x, (m + y) x ≠ 0 → x ∈ categoryVariables q ξ 1 := fun m y hm hy hdom x hx =>
    mem_categoryVariables_of_add_lowerCone hq hd hlaced hξ
      (fun i j h => by have := hadd h; rcases hξ i with h' | h' <;> omega) hm hy hdom hx
  have hiff : ∀ V : TypeOneModule C q, mem V ↔ ∀ m, (qCharacter C q V).coeff m ≠ 0 →
      IsDominant m → ∀ x, m x ≠ 0 → x ∈ categoryVariables q ξ 1 :=
    fun V => isInCategoryC_iff_dominant hfin hq hkey V
  refine ⟨fun N M P f g => isInCategoryC_iff_of_exact hq hiff f g,
    hasFiniteClusterType_of_cartanCounterpart hfin hd
      (fun i j => hernandezLeclercMatrix_skew (cartan_comm_of_isSymmetric hd) hI₀ i j)
      (finite_clusterVariables_hernandezLeclercMatrix hfin hd hI₀)
      (cartanCounterpart_hernandezLeclercMatrix hfin hd), ?_⟩
  obtain ⟨φ, hφ, hinj⟩ := exists_injective_addMonoidHom_qCharacter C q hfin hq
  have hq' : ∀ k : ℕ, k ≠ 0 → q ^ k ≠ 1 := fun k hk h =>
    hq (isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero hk, h⟩)
  choose W hW using fun i k a => exists_typeOneModule_isKirillovReshetikhin (C := C) hfin hq' i k a
  -- the fundamental characters
  let v : Fin n ⊕ Fin n → Fin n × ℂˣ :=
    Sum.elim (fun i => (i, q ^ (2 - ξ i))) fun i => (i, q ^ (3 * ξ i))
  let g : Fin n ⊕ Fin n → QCharacterRing (Fin n) := fun u =>
    qCharacter C q (W (v u).1 1 (v u).2)
  have hinjz : Function.Injective fun e : ℤ => q ^ e :=
    injective_zpow_iff_not_isOfFinOrder.mpr hq
  have hv : Function.Injective v := by
    rintro (i | i) (j | j) h <;> obtain ⟨rfl, h⟩ := Prod.mk.inj h
    · rfl
    · have := hinjz h; rcases hξ i with h' | h' <;> omega
    · have := hinjz h; rcases hξ i with h' | h' <;> omega
    · rfl
  have hrange : ∀ p, p ∈ Set.range v ↔ p ∈ categoryVariables q ξ 1 := by
    rintro ⟨i, z⟩
    constructor
    · rintro ⟨u | u, hu⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hu
      · rcases hξ u with h | h
        · exact ⟨1, le_rfl, by simp [h]⟩
        · exact ⟨0, Nat.zero_le 1, by simp [h]⟩
      · rcases hξ u with h | h
        · exact ⟨0, Nat.zero_le 1, by simp [h]⟩
        · exact ⟨1, le_rfl, by simp [h]⟩
    · rintro ⟨k, hk, hz⟩
      obtain rfl : z = q ^ (2 * (k : ℤ) + ξ i) := hz
      rcases hξ i with h | h <;> interval_cases k
      exacts [⟨Sum.inr i, by simp [v, h]⟩, ⟨Sum.inl i, by simp [v, h]⟩,
        ⟨Sum.inl i, by simp [v, h]⟩, ⟨Sum.inr i, by simp [v, h]⟩]
  have hg : ∀ u, HasTopMonomial C q (g u) (Finsupp.single (v u) 1) := fun u => by
    have hs := isStringCharacter_qCharacter hfin hq (hW (v u).1 1 (v u).2)
    have hY : stringExponent (qPow C q (v u).1) (v u).1 1 (v u).2 = Finsupp.single (v u) 1 := by
      simp [stringExponent]
    exact ⟨hY ▸ (qCharacter_kirillovReshetikhin hfin hq (hW (v u).1 1 (v u).2)).1,
      fun r hr => hY ▸ hs.exists_cone hr⟩
  have hgker : ∀ u i, screeningOperator C q i (g u) = 0 := fun u i =>
    screeningOperator_qCharacter C hfin hq (W (v u).1 1 (v u).2).typeOne i
  have hkey' : ∀ m y : Fin n × ℂˣ →₀ ℤ, (∀ x, m x ≠ 0 → x ∈ Set.range v) → y ∈ lowerCone C q →
      (∀ x, 0 ≤ (m + y) x) → ∀ x, (m + y) x ≠ 0 → x ∈ Set.range v := fun m y hm hy hdom x hx =>
    (hrange x).2 (hkey m y (fun x hx => (hrange x).1 (hm x hx)) hy hdom x hx)
  let G : MvPolynomial (Fin n ⊕ Fin n) ℤ →ₐ[ℤ] QCharacterRing (Fin n) := MvPolynomial.aeval g
  -- a module is in `C_1` exactly when its q-character is a polynomial in the fundamental ones
  have hmemG : ∀ V : TypeOneModule C q, mem V ↔ ∃ P, G P = qCharacter C q V := fun V => by
    rw [hiff]
    refine ⟨fun h => mem_range_aeval_of_dominant_monomials hfin hq hv hgker hg hkey'
      (screeningOperator_qCharacter C hfin hq V.typeOne)
      fun m hm hdom x hx => (hrange x).2 (h m hm hdom x hx), ?_⟩
    rintro ⟨P, hP⟩ m hm hdom x hx
    exact (hrange x).1 (dominant_monomial_aeval hfin hq hg hkey' P (hP.symm ▸ hm) hdom x hx)
  -- the image of the Grothendieck group of `C_1`
  have himage : ∀ Q, Q ∈ (classGroup C q mem).map φ ↔ ∃ P, G P = Q := by
    intro Q
    constructor
    · intro hQ
      suffices h : (classGroup C q mem).map φ ≤ G.toRingHom.toAddMonoidHom.range from h hQ
      rw [classGroup, AddMonoidHom.map_closure, AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨V, hV, rfl⟩, rfl⟩
      obtain ⟨P, hP⟩ := (hmemG V).1 hV
      exact ⟨P, hP.trans (hφ V).symm⟩
    · rintro ⟨P, rfl⟩
      refine mem_of_dominant_monomials hfin hq (fun m => ∀ x, m x ≠ 0 → x ∈ Set.range v)
        (fun Q hQ i => ?_) (fun Q hQ m => ?_) (fun m hm hpm => ?_)
        (fun i => screeningOperator_aeval hgker i P)
        (fun m hm hdom => dominant_monomial_aeval hfin hq hg hkey' P hm hdom)
      · rw [classGroup, AddMonoidHom.map_closure] at hQ
        induction hQ using AddSubgroup.closure_induction with
        | mem Q hQ =>
          obtain ⟨_, ⟨V, -, rfl⟩, rfl⟩ := hQ
          rw [hφ]
          exact screeningOperator_qCharacter C hfin hq V.typeOne i
        | zero => exact map_zero _
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | neg a _ ha => rw [map_neg, ha, neg_zero]
      · rw [classGroup, AddMonoidHom.map_closure] at hQ
        intro hm hdom x hx
        obtain ⟨P', rfl⟩ : ∃ P', G P' = Q := by
          suffices h : AddSubgroup.closure (φ '' (RepGroup.of C q '' {V | mem V})) ≤
              G.toRingHom.toAddMonoidHom.range from h hQ
          rw [AddSubgroup.closure_le]
          rintro _ ⟨_, ⟨V, hV, rfl⟩, rfl⟩
          obtain ⟨P', hP'⟩ := (hmemG V).1 hV
          exact ⟨P', hP'.trans (hφ V).symm⟩
        exact dominant_monomial_aeval hfin hq hg hkey' P' hm hdom x hx
      · obtain ⟨V, hVs, hV⟩ := exists_typeOne_hasTopMonomial hfin hq hm
        refine ⟨_, AddSubgroup.mem_map_of_mem φ (AddSubgroup.subset_closure ⟨V, ?_, rfl⟩),
          (hφ V).symm ▸ hV⟩
        show mem V
        rw [hiff]
        intro r hr hdom x hx
        obtain ⟨y, hy, rfl⟩ := hV.2 r hr
        exact hkey m y (fun x hx => (hrange x).1 (hpm x hx)) hy hdom x hx
  have hGinj : Function.Injective G := injective_aeval_of_hasTopMonomial hfin hq hv hg
  -- polynomials for the members of the cluster algebra
  have hdiag : ∀ i, 0 ≤ C.cartan i i := fun i => by rw [C.cartan_diag]; norm_num
  have hclu : (neighbourHom C.cartan).range = clusterSubring S :=
    range_neighbourHom (cartan_comm_of_isSymmetric hd) hI₀ hdiag
  choose poly hpoly using fun a : clusterSubring S =>
    show ∃ P, neighbourHom C.cartan P = (a : FractionRing (MvPolynomial (Fin (n + n)) ℚ)) from
      RingHom.mem_range.1 (hclu.symm ▸ a.2)
  have hψ := injective_neighbourHom C.cartan
  have hpoly_eq : ∀ (a : clusterSubring S) P,
      neighbourHom C.cartan P = (a : FractionRing (MvPolynomial (Fin (n + n)) ℚ)) → poly a = P :=
    fun a P hP => hψ ((hpoly a).trans hP.symm)
  choose cls hcls hclsφ using fun P => AddSubgroup.mem_map.1 ((himage (G P)).2 ⟨P, rfl⟩)
  let Φ : clusterSubring S →+ RepGroup C q :=
    AddMonoidHom.mk' (fun a => cls (poly a)) fun a b => hinj (by
      rw [map_add, hclsφ, hclsφ, hclsφ,
        hpoly_eq (a + b) (poly a + poly b) (by rw [map_add, hpoly, hpoly]; rfl), map_add])
  have hΦ : ∀ a, φ (Φ a) = G (poly a) := fun a => hclsφ _
  have hΦeq : ∀ a P (V : TypeOneModule C q),
      neighbourHom C.cartan P = (a : clusterSubring S).1 → G P = qCharacter C q V →
        Φ a = RepGroup.of C q V :=
    fun a P V hP hV => hinj (by rw [hΦ, hpoly_eq a P hP, hV, hφ])
  refine ⟨Φ, ⟨?_, ?_, ?_, ?_, ?_⟩, fun i => ⟨?_, ?_, ?_⟩⟩
  · intro a b h
    have h' := congrArg φ h
    rw [hΦ, hΦ] at h'
    exact Subtype.ext ((hpoly a).symm.trans ((congrArg _ (hGinj h')).trans (hpoly b)))
  · refine le_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨a, rfl⟩
      exact hcls _
    · obtain ⟨P, hP⟩ := (himage (φ z)).1 (AddSubgroup.mem_map_of_mem φ hz)
      refine ⟨⟨neighbourHom C.cartan P, hclu ▸ ⟨P, rfl⟩⟩, hinj ?_⟩
      rw [hΦ, hpoly_eq _ P rfl, hP]
  · obtain ⟨V, hV⟩ := exists_isTrivialModule (C := C) (q := q)
    have h1 := qCharacter_of_isTrivialModule hq V hV
    exact ⟨V, hV, (hmemG V).2 ⟨1, by rw [map_one, h1]⟩,
      hΦeq 1 1 V (map_one _) (by rw [map_one, h1])⟩
  · intro V U hV hU
    obtain ⟨T, hT⟩ := htensor V U
    obtain ⟨P, hP⟩ := (hmemG V).1 hV
    obtain ⟨P', hP'⟩ := (hmemG U).1 hU
    exact ⟨T, hT, (hmemG T).2 ⟨P * P', by
      rw [map_mul, hP, hP', qCharacter_of_isTensorProduct hfin hsimple hq V U T hT]⟩⟩
  · intro a b V U T _ _ hT ha hb
    have ha' := (hΦ a).symm.trans ((congrArg φ ha).trans (hφ V))
    have hb' := (hΦ b).symm.trans ((congrArg φ hb).trans (hφ U))
    refine hΦeq (a * b) (poly a * poly b) T (by rw [map_mul, hpoly, hpoly]; rfl) ?_
    rw [map_mul, ha', hb', qCharacter_of_isTensorProduct hfin hsimple hq V U T hT]
  · refine ⟨W i 1 (q ^ (2 - ξ i)), hW _ _ _, ⟨x (Fin.castAdd n i),
      Subring.subset_closure ⟨S, Relation.ReflTransGen.refl, _, rfl⟩⟩, rfl,
      hΦeq _ (X (Sum.inl i)) _ ?_ ?_⟩
    · simp [neighbourHom, indeterminates, x]
    · simp [G, g, v]
  · refine ⟨W i 2 (q ^ ξ i), hW _ _ _, ⟨x (Fin.natAdd n i),
      Subring.subset_closure ⟨S, Relation.ReflTransGen.refl, _, rfl⟩⟩, rfl,
      hΦeq _ (frozenElement (neighbourVertices C.cartan) i) _
        (neighbourHom_frozenElement C.cartan i) ?_⟩
    -- the T-system
    set L := (neighbourVertices C.cartan i).toList with hL
    have hmem : ∀ j, j ∈ L ↔ j ≠ i ∧ C.cartan j i ≠ 0 := fun j => by
      rw [hL, Finset.mem_toList, neighbourVertices, Finset.mem_filter]
      constructor
      · rintro ⟨-, h⟩
        refine ⟨fun he => ?_, h.ne⟩
        subst he
        exact (hdiag j).not_gt h
      · rintro ⟨hji, h⟩
        exact ⟨Finset.mem_univ j, lt_of_le_of_ne (C.cartan_nonpos j i hji) h⟩
    have hts := qCharacter_tSystem hfin hq W hW i le_rfl (q ^ ξ i)
      (Finset.nodup_toList _) hmem
    have hzero : qCharacter C q (W i 0 (q ^ ξ i * q ^ (2 * C.d i))) = 1 := by
      obtain ⟨h1, h2⟩ := qCharacter_kirillovReshetikhin hfin hq (hW i 0 (q ^ ξ i * q ^ (2 * C.d i)))
      rw [stringExponent_zero] at h1 h2
      refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
      rcases eq_or_ne m 0 with rfl | hm
      · rw [h1, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne hm]
        exact by_contra fun h => (h2 m h hm).1 rfl
    have hfac : ∀ j ∈ L, tSystemParameters C q i j 1 (q ^ ξ i) = [(1, q ^ (2 - ξ j))] := by
      intro j hj
      obtain ⟨hji, hne⟩ := (hmem j).1 hj
      have h1 := hlaced j i hji
      have h2 := C.cartan_nonpos j i hji
      rw [tSystemParameters, if_pos (by omega), if_neg (by rw [hd i, hd j]; omega),
        if_neg (by rw [hd i, hd j]; omega), qPow, hd i, pow_one, ← zpow_add_one]
      have := hadd (i := j) (j := i) (by omega)
      congr 3
      omega
    rw [List.map_flatMap, List.flatMap_congr (fun j hj => by rw [hfac j hj])] at hts
    simp only [List.map_cons, List.map_nil, ← List.map_eq_flatMap, hzero,
      mul_one] at hts
    rw [Finset.prod_map_toList] at hts
    simp only [G, frozenElement, map_sub, map_mul, map_prod, MvPolynomial.aeval_X, g, v,
      Sum.elim_inl, Sum.elim_inr]
    rw [hd i, mul_one] at hts
    have hpair : qCharacter C q (W i 1 (q ^ (2 - ξ i))) * qCharacter C q (W i 1 (q ^ (3 * ξ i))) =
        qCharacter C q (W i 1 (q ^ ξ i)) * qCharacter C q (W i 1 (q ^ ξ i * q ^ 2)) := by
      have h2 : q ^ ξ i * q ^ 2 = q ^ (ξ i + 2) := by rw [← zpow_natCast, ← zpow_add]; rfl
      rw [h2]
      rcases hξ i with h | h <;> rw [h]
      · rw [mul_comm, show (3 : ℤ) * 0 = 0 from rfl, show (2 : ℤ) - 0 = 0 + 2 from rfl]
      · rw [show (2 : ℤ) - 1 = 1 from rfl, show (3 : ℤ) * 1 = 1 + 2 from rfl]
    rw [hpair, hts]
    exact add_sub_cancel_right _ _
  · refine ⟨W i 1 (q ^ (3 * ξ i)), hW _ _ _, ⟨neighbourVariable C.cartan i,
      hclu ▸ ⟨X (Sum.inr i), by simp [neighbourHom]⟩⟩, rfl, hΦeq _ (X (Sum.inr i)) _ ?_ ?_⟩
    · simp [neighbourHom]
    · simp [G, g, v]

/-- The Grothendieck ring of `C_1` is the cluster algebra, given the tensor products of type 1
modules. -/
theorem exists_classRingIso_categoryC_one_of_exists_isTensorProduct (hfin : C.IsFiniteType)
    (hsimple : C.IsIndecomposable) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    (htensor : ∀ V W : TypeOneModule C q, ∃ T, IsTensorProduct C q V W T) :
    let x : Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ) := fun u =>
      algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (X u)
    let S := (x, (-hernandezLeclercMatrix C.cartan I₀))
    let mem := IsInCategoryC C q (bipartiteHeight I₀) 1
    (∀ (N M P : TypeOneModule C q) (f : N →ₗ[QuantumAffine C q] M)
      (g : M →ₗ[QuantumAffine C q] P), Function.Injective f → Function.Surjective g →
        Function.Exact f g → (mem M ↔ mem N ∧ mem P)) ∧
    HasFiniteClusterType S C.cartan ∧
    ∃ Φ : clusterSubring S →+ RepGroup C q, IsClassRingIso C q mem Φ ∧
      ∀ i, (∃ V : TypeOneModule C q,
          IsKirillovReshetikhin C q V i 1 (q ^ (2 - bipartiteHeight I₀ i)) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.castAdd n i) ∧
            Φ a = RepGroup.of C q V) ∧
        ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i 2 (q ^ bipartiteHeight I₀ i) ∧
          ∃ a : clusterSubring S, (a : FractionRing _) = x (Fin.natAdd n i) ∧
            Φ a = RepGroup.of C q V :=
  let ⟨hex, htype, Φ, hΦ, hval⟩ :=
    exists_classRingIso_neighbours_of_exists_isTensorProduct hfin hsimple hd hI₀ hq htensor
  ⟨hex, htype, Φ, hΦ, fun i => ⟨(hval i).1, (hval i).2.1⟩⟩

end QuantumGroup.QuantumAffine
