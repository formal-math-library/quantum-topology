import Canon.Lemmas.Soergel.Contraction

/-!
# Koszul cochains and the last variable

A family indexed by the sets of `n + 1` variables is the same as two families indexed by the
sets of the first `n` variables: its values on the sets that do not contain the last variable
(`Soergel.BimoduleComplex.restrictFamily` at the last variable) and its values on the sets that
contain it (`Soergel.BimoduleComplex.restrictLast`). In these terms the Koszul differential is
the Koszul differential of the first `n` variables on both families, plus the operator
`m ↦ x m - m x` of the last variable `x`, from the first family to the second, with the sign
`(-1) ^ |I|`.
-/

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Families

variable {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The last variable is not in the image of a set of the first variables. -/
theorem last_notMem_map (J : Finset (Fin n)) :
    Fin.last n ∉ J.map (Fin.last n).succAboveEmb := by
  rw [Finset.mem_map]
  rintro ⟨i, -, hi⟩
  exact Fin.succAbove_ne _ i hi

/-- The first variables of the set obtained by adding the last variable to the image of a set
of the first variables are the elements of that set. -/
theorem filter_succAbove_insert_last (J : Finset (Fin n)) :
    (Finset.univ.filter fun i =>
      (Fin.last n).succAbove i ∈ insert (Fin.last n) (J.map (Fin.last n).succAboveEmb)) = J := by
  ext i
  simp

/-- A set that contains the last variable is obtained by adding it to the image of the set of
its first variables. -/
theorem insert_last_map_filter {I : Finset (Fin (n + 1))} (h : Fin.last n ∈ I) :
    insert (Fin.last n) ((Finset.univ.filter fun i =>
      (Fin.last n).succAbove i ∈ I).map (Fin.last n).succAboveEmb) = I := by
  have h1 := map_filter_succAbove (Fin.last n) (Finset.notMem_erase (Fin.last n) I)
  have h2 : (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ I.erase (Fin.last n)) =
      Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ I := by
    ext i
    simp
  rw [h2] at h1
  rw [h1, Finset.insert_erase h]

/-- The values of a family on the sets that contain the last variable, indexed by the sets of
the first `n` variables. -/
def restrictLast (k : Type) [CommRing k] (V : Type) [AddCommGroup V] [Module k V] :
    (Finset (Fin (n + 1)) → V) →ₗ[k] (Finset (Fin n) → V) :=
  LinearMap.pi fun J =>
    LinearMap.proj (insert (Fin.last n) (J.map (Fin.last n).succAboveEmb))

/-- The value of `restrictLast` at a set. -/
theorem restrictLast_apply (φ : Finset (Fin (n + 1)) → V) (J : Finset (Fin n)) :
    restrictLast k V φ J = φ (insert (Fin.last n) (J.map (Fin.last n).succAboveEmb)) :=
  rfl

/-- The family on the sets of `n + 1` variables that is a given family on the sets that do not
contain the last variable and zero on the other sets. -/
def inRest (k : Type) [CommRing k] (V : Type) [AddCommGroup V] [Module k V] :
    (Finset (Fin n) → V) →ₗ[k] (Finset (Fin (n + 1)) → V) :=
  LinearMap.pi fun I =>
    if Fin.last n ∈ I then 0
    else LinearMap.proj (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ I)

/-- The family on the sets of `n + 1` variables that is a given family on the sets that contain
the last variable and zero on the other sets. -/
def inLast (k : Type) [CommRing k] (V : Type) [AddCommGroup V] [Module k V] :
    (Finset (Fin n) → V) →ₗ[k] (Finset (Fin (n + 1)) → V) :=
  LinearMap.pi fun I =>
    if Fin.last n ∈ I then
      LinearMap.proj (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ I)
    else 0

/-- The value of `inRest` at a set that contains the last variable. -/
theorem inRest_apply_of_mem {I : Finset (Fin (n + 1))} (h : Fin.last n ∈ I)
    (c : Finset (Fin n) → V) : inRest k V c I = 0 := by
  simp [inRest, h]

/-- The value of `inRest` at a set that does not contain the last variable. -/
theorem inRest_apply_of_notMem {I : Finset (Fin (n + 1))} (h : Fin.last n ∉ I)
    (c : Finset (Fin n) → V) :
    inRest k V c I = c (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ I) := by
  simp [inRest, h]

/-- The value of `inLast` at a set that contains the last variable. -/
theorem inLast_apply_of_mem {I : Finset (Fin (n + 1))} (h : Fin.last n ∈ I)
    (c : Finset (Fin n) → V) :
    inLast k V c I = c (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ I) := by
  simp [inLast, h]

/-- The value of `inLast` at a set that does not contain the last variable. -/
theorem inLast_apply_of_notMem {I : Finset (Fin (n + 1))} (h : Fin.last n ∉ I)
    (c : Finset (Fin n) → V) : inLast k V c I = 0 := by
  simp [inLast, h]

/-- `inRest c` is `c` on the sets that do not contain the last variable. -/
@[simp]
theorem restrictFamily_inRest (c : Finset (Fin n) → V) :
    restrictFamily k V (Fin.last n) (inRest k V c) = c := by
  funext J
  rw [restrictFamily_apply, inRest_apply_of_notMem (last_notMem_map J), filter_succAbove_map]

/-- `inRest c` vanishes on the sets that contain the last variable. -/
@[simp]
theorem restrictLast_inRest (c : Finset (Fin n) → V) :
    restrictLast k V (inRest k V c) = 0 := by
  funext J
  rw [restrictLast_apply, inRest_apply_of_mem (Finset.mem_insert_self _ _)]
  rfl

/-- `inLast c` vanishes on the sets that do not contain the last variable. -/
@[simp]
theorem restrictFamily_inLast (c : Finset (Fin n) → V) :
    restrictFamily k V (Fin.last n) (inLast k V c) = 0 := by
  funext J
  rw [restrictFamily_apply, inLast_apply_of_notMem (last_notMem_map J)]
  rfl

/-- `inLast c` is `c` on the sets that contain the last variable. -/
@[simp]
theorem restrictLast_inLast (c : Finset (Fin n) → V) :
    restrictLast k V (inLast k V c) = c := by
  funext J
  rw [restrictLast_apply, inLast_apply_of_mem (Finset.mem_insert_self _ _),
    filter_succAbove_insert_last]

/-- Two families on the sets of `n + 1` variables agree when they agree on the sets that do not
contain the last variable and on the sets that contain it. -/
theorem ext_last {φ ψ : Finset (Fin (n + 1)) → V}
    (h0 : restrictFamily k V (Fin.last n) φ = restrictFamily k V (Fin.last n) ψ)
    (h1 : restrictLast k V φ = restrictLast k V ψ) : φ = ψ := by
  funext I
  by_cases h : Fin.last n ∈ I
  · have := congrFun h1 (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ I)
    rwa [restrictLast_apply, restrictLast_apply, insert_last_map_filter h] at this
  · have := congrFun h0 (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ I)
    rwa [restrictFamily_apply, restrictFamily_apply, map_filter_succAbove _ h] at this

/-- `restrictLast` commutes with the maps applied to the values of the families. -/
theorem restrictLast_compLeft (g : V →ₗ[k] W) (φ : Finset (Fin (n + 1)) → V) :
    restrictLast k W (LinearMap.compLeft g (Finset (Fin (n + 1))) φ) =
      LinearMap.compLeft g (Finset (Fin n)) (restrictLast k V φ) :=
  rfl

/-- `inRest` commutes with the maps applied to the values of the families. -/
theorem inRest_compLeft (g : V →ₗ[k] W) (c : Finset (Fin n) → V) :
    inRest k W (LinearMap.compLeft g (Finset (Fin n)) c) =
      LinearMap.compLeft g (Finset (Fin (n + 1))) (inRest k V c) := by
  funext I
  by_cases h : Fin.last n ∈ I
  · rw [inRest_apply_of_mem h, LinearMap.compLeft_apply, Function.comp_apply,
      inRest_apply_of_mem h, map_zero]
  · rw [inRest_apply_of_notMem h, LinearMap.compLeft_apply, Function.comp_apply,
      LinearMap.compLeft_apply, Function.comp_apply, inRest_apply_of_notMem h]

/-- `inLast` commutes with the maps applied to the values of the families. -/
theorem inLast_compLeft (g : V →ₗ[k] W) (c : Finset (Fin n) → V) :
    inLast k W (LinearMap.compLeft g (Finset (Fin n)) c) =
      LinearMap.compLeft g (Finset (Fin (n + 1))) (inLast k V c) := by
  funext I
  by_cases h : Fin.last n ∈ I
  · rw [inLast_apply_of_mem h, LinearMap.compLeft_apply, Function.comp_apply,
      LinearMap.compLeft_apply, Function.comp_apply, inLast_apply_of_mem h]
  · rw [inLast_apply_of_notMem h, LinearMap.compLeft_apply, Function.comp_apply,
      inLast_apply_of_notMem h, map_zero]

/-- The sign operator on the families indexed by the sets of variables: multiplication by
`(-1) ^ |I|` at the set `I`. -/
def signFamily (k : Type) [CommRing k] {n : ℕ} (V : Type) [AddCommGroup V] [Module k V] :
    (Finset (Fin n) → V) →ₗ[k] (Finset (Fin n) → V) :=
  LinearMap.pi fun I => ((-1 : ℤ) ^ I.card) • LinearMap.proj I

/-- The value of the sign operator at a set. -/
theorem signFamily_apply (c : Finset (Fin n) → V) (I : Finset (Fin n)) :
    signFamily k V c I = ((-1 : ℤ) ^ I.card) • c I := by
  simp [signFamily]

/-- The sign operator is an involution. -/
@[simp]
theorem signFamily_signFamily (c : Finset (Fin n) → V) :
    signFamily k V (signFamily k V c) = c := by
  funext I
  rw [signFamily_apply, signFamily_apply, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_smul]

/-- The sign operator commutes with the maps applied to the values of the families. -/
theorem signFamily_compLeft (g : V →ₗ[k] W) (c : Finset (Fin n) → V) :
    signFamily k W (LinearMap.compLeft g (Finset (Fin n)) c) =
      LinearMap.compLeft g (Finset (Fin n)) (signFamily k V c) := by
  funext I
  simp [signFamily_apply]


/-- A set that contains the last variable has one element more than the set of its first
variables. -/
theorem card_filter_succAbove_of_mem {I : Finset (Fin (n + 1))} (h : Fin.last n ∈ I) :
    (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ I).card + 1 = I.card := by
  conv_rhs => rw [← insert_last_map_filter h]
  rw [Finset.card_insert_of_notMem (last_notMem_map _), Finset.card_map]

/-- A set that does not contain the last variable has as many elements as the set of its first
variables. -/
theorem card_filter_succAbove_of_notMem {I : Finset (Fin (n + 1))} (h : Fin.last n ∉ I) :
    (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ I).card = I.card := by
  conv_rhs => rw [← map_filter_succAbove (Fin.last n) h]
  rw [Finset.card_map]

/-- The sign operator commutes with the restriction to the sets that do not contain a
variable. -/
theorem restrictFamily_signFamily (p : Fin (n + 1)) (φ : Finset (Fin (n + 1)) → V) :
    restrictFamily k V p (signFamily k V φ) = signFamily k V (restrictFamily k V p φ) := by
  funext J
  rw [restrictFamily_apply, signFamily_apply, signFamily_apply, restrictFamily_apply,
    Finset.card_map]

/-- The sign operator anticommutes with `inLast`. -/
theorem signFamily_inLast (c : Finset (Fin n) → V) :
    signFamily k V (inLast k V c) = -inLast k V (signFamily k V c) := by
  funext I
  by_cases h : Fin.last n ∈ I
  · rw [signFamily_apply, Pi.neg_apply, inLast_apply_of_mem h, inLast_apply_of_mem h,
      signFamily_apply, ← card_filter_succAbove_of_mem h, pow_succ, mul_neg, mul_one, neg_smul]
  · rw [signFamily_apply, Pi.neg_apply, inLast_apply_of_notMem h, inLast_apply_of_notMem h,
      smul_zero, neg_zero]

end Families

section Koszul

/-- The sign of the last variable in a set: minus one to the number of the other elements. -/
theorem koszulSign_last (I : Finset (Fin (n + 1))) :
    koszulSign I (Fin.last n) = (-1) ^ (I.erase (Fin.last n)).card := by
  have h : (I.filter fun x => x < Fin.last n) = I.erase (Fin.last n) := by
    ext x
    rw [Finset.mem_filter, Finset.mem_erase, Fin.lt_last_iff_ne_last, and_comm]
  rw [koszulSign, h]

variable (M : BimoduleComplex k (n + 1))

/-- The Koszul differential of the first `n` variables of a complex of graded bimodules over the
polynomial ring in `n + 1` variables. -/
def koszulDInit : (Finset (Fin n) → M.carrier) →ₗ[k] (Finset (Fin n) → M.carrier) :=
  (M.restrictVariables (Fin.last n).succAbove).koszulD

/-- The Koszul differential on the sets that do not contain the last variable is the Koszul
differential of the other variables. -/
theorem restrictFamily_last_koszulD (φ : Finset (Fin (n + 1)) → M.carrier) :
    restrictFamily k M.carrier (Fin.last n) (M.koszulD φ) =
      M.koszulDInit (restrictFamily k M.carrier (Fin.last n) φ) :=
  restrictFamily_koszulD M (Fin.last n) φ

/-- The Koszul differential on the sets that contain the last variable `x`: the Koszul
differential of the other variables, plus the operator `m ↦ x m - m x` applied to the values
on the sets that do not contain `x`, with the sign `(-1) ^ |J|`. -/
theorem restrictLast_koszulD (φ : Finset (Fin (n + 1)) → M.carrier) :
    restrictLast k M.carrier (M.koszulD φ) =
      M.koszulDInit (restrictLast k M.carrier φ) +
        signFamily k M.carrier (LinearMap.compLeft (M.theta (Fin.last n)) (Finset (Fin n))
          (restrictFamily k M.carrier (Fin.last n) φ)) := by
  funext J
  rw [restrictLast_apply, koszulD_apply, Finset.sum_insert (last_notMem_map J), Pi.add_apply,
    signFamily_apply]
  refine (add_comm _ _).trans ?_
  congr 1
  · rw [Finset.sum_map]
    refine Eq.trans ?_ (koszulD_apply (M.restrictVariables (Fin.last n).succAbove) _ J).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.succAboveEmb_apply, koszulSign_insert_of_le (Fin.le_last _),
      koszulSign_map_succAbove, Finset.erase_insert_of_ne (Fin.succAbove_ne _ i).symm,
      ← Fin.succAboveEmb_apply, ← Finset.map_erase]
    rfl
  · rw [koszulSign_last, Finset.erase_insert (last_notMem_map J), Finset.card_map]
    rfl

/-- The Koszul differential of a family supported on the sets that do not contain the last
variable `x`: the Koszul differential of the other variables, and the operator `m ↦ x m - m x`
into the sets that contain `x`, with the sign `(-1) ^ |J|`. -/
theorem koszulD_inRest (c : Finset (Fin n) → M.carrier) :
    M.koszulD (inRest k M.carrier c) =
      inRest k M.carrier (M.koszulDInit c) +
        inLast k M.carrier (signFamily k M.carrier
          (LinearMap.compLeft (M.theta (Fin.last n)) (Finset (Fin n)) c)) := by
  refine ext_last (k := k) ?_ ?_
  · rw [restrictFamily_last_koszulD, map_add, restrictFamily_inRest, restrictFamily_inRest,
      restrictFamily_inLast, add_zero]
  · rw [restrictLast_koszulD, map_add, restrictLast_inRest, restrictLast_inLast,
      restrictFamily_inRest, restrictLast_inRest, map_zero, zero_add]

/-- The Koszul differential of a family supported on the sets that contain the last variable
is the Koszul differential of the other variables. -/
theorem koszulD_inLast (c : Finset (Fin n) → M.carrier) :
    M.koszulD (inLast k M.carrier c) = inLast k M.carrier (M.koszulDInit c) := by
  refine ext_last (k := k) ?_ ?_
  · rw [restrictFamily_last_koszulD, restrictFamily_inLast, restrictFamily_inLast, map_zero]
  · rw [restrictLast_koszulD, restrictLast_inLast, restrictLast_inLast, restrictFamily_inLast,
      map_zero, map_zero, add_zero]

end Koszul

section Sign

variable (M : BimoduleComplex k n)

/-- The Koszul differential anticommutes with the sign operator. -/
theorem koszulD_signFamily (c : Finset (Fin n) → M.carrier) :
    M.koszulD (signFamily k M.carrier c) = -signFamily k M.carrier (M.koszulD c) := by
  funext I
  rw [koszulD_apply, Pi.neg_apply, signFamily_apply, koszulD_apply, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [signFamily_apply, map_zsmul, ← Finset.card_erase_add_one hi, pow_succ, mul_neg, mul_one,
    neg_smul, neg_neg, smul_comm]

/-- The sign operator preserves the Koszul cochains of every tridegree. -/
theorem signFamily_mem_hochschildCochain {a j b : ℤ} {c : Finset (Fin n) → M.carrier}
    (hc : c ∈ M.hochschildCochain a j b) :
    signFamily k M.carrier c ∈ M.hochschildCochain a j b := by
  intro I
  rw [signFamily_apply]
  refine ⟨zsmul_mem (hc I).1 _, fun hI => ?_⟩
  rw [(hc I).2 hI, smul_zero]

end Sign

section ThetaHom

/-- A linear map between two complexes of graded bimodules over the same polynomial ring which
commutes with the operators `m ↦ x_i m - m x_i` and carries the part of bidegree `(a, b)` into
the part of bidegree `(a + p, b + q)`. -/
structure IsThetaHom (M N : BimoduleComplex k n) (p q : ℤ) (g : M.carrier →ₗ[k] N.carrier) :
    Prop where
  theta : ∀ i m, g (M.theta i m) = N.theta i (g m)
  mem : ∀ a b m, m ∈ M.piece a b → g m ∈ N.piece (a + p) (b + q)

namespace IsThetaHom

variable {M N : BimoduleComplex k n} {p q : ℤ} {g : M.carrier →ₗ[k] N.carrier}

/-- A linear map that commutes with the operators `m ↦ x_i m - m x_i`, applied to the values
of the families, commutes with the Koszul differentials. -/
theorem koszulD_compLeft (hg : IsThetaHom M N p q g) (φ : Finset (Fin n) → M.carrier) :
    N.koszulD (LinearMap.compLeft g (Finset (Fin n)) φ) =
      LinearMap.compLeft g (Finset (Fin n)) (M.koszulD φ) := by
  funext I
  rw [koszulD_apply, LinearMap.compLeft_apply, Function.comp_apply, koszulD_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, hg.theta, LinearMap.compLeft_apply, Function.comp_apply]

/-- A linear map of bidegree `(p, q)`, applied to the values of the families, maps the Koszul
cochains of tridegree `(a, j, b)` to those of tridegree `(a + p, j, b + q)`. -/
theorem compLeft_mem (hg : IsThetaHom M N p q g) {a a' j b b' : ℤ} (ha : a + p = a')
    (hb : b + q = b') {φ : Finset (Fin n) → M.carrier} (hφ : φ ∈ M.hochschildCochain a j b) :
    LinearMap.compLeft g (Finset (Fin n)) φ ∈ N.hochschildCochain a' j b' := by
  subst ha hb
  intro I
  rw [LinearMap.compLeft_apply, Function.comp_apply]
  refine ⟨?_, fun hI => ?_⟩
  · have h := hg.mem _ _ _ (hφ I).1
    rwa [add_right_comm] at h
  · rw [(hφ I).2 hI, map_zero]

end IsThetaHom

variable {M M' : BimoduleComplex k (n + 1)} {C : BimoduleComplex k n} {p q : ℤ}

/-- The Koszul differential of the first variables anticommutes with the sign operator. -/
theorem koszulDInit_signFamily (M : BimoduleComplex k (n + 1)) (c : Finset (Fin n) → M.carrier) :
    M.koszulDInit (signFamily k M.carrier c) = -signFamily k M.carrier (M.koszulDInit c) :=
  koszulD_signFamily (M.restrictVariables (Fin.last n).succAbove) c

/-- A linear map from a complex over `n + 1` variables to a complex over `n` variables that
commutes with the operators `m ↦ x_i m - m x_i` of the first `n` variables intertwines the
Koszul differential of the first variables with the Koszul differential. -/
theorem IsThetaHom.koszulD_compLeft_init {g : M.carrier →ₗ[k] C.carrier}
    (hg : IsThetaHom (M.restrictVariables (Fin.last n).succAbove) C p q g)
    (c : Finset (Fin n) → M.carrier) :
    C.koszulD (LinearMap.compLeft g (Finset (Fin n)) c) =
      LinearMap.compLeft g (Finset (Fin n)) (M.koszulDInit c) :=
  hg.koszulD_compLeft c

/-- A linear map from a complex over `n` variables to a complex over `n + 1` variables that
commutes with the operators `m ↦ x_i m - m x_i` of the first `n` variables intertwines the
Koszul differential with the Koszul differential of the first variables. -/
theorem IsThetaHom.koszulDInit_compLeft {g : C.carrier →ₗ[k] M.carrier}
    (hg : IsThetaHom C (M.restrictVariables (Fin.last n).succAbove) p q g)
    (χ : Finset (Fin n) → C.carrier) :
    M.koszulDInit (LinearMap.compLeft g (Finset (Fin n)) χ) =
      LinearMap.compLeft g (Finset (Fin n)) (C.koszulD χ) :=
  hg.koszulD_compLeft χ

/-- A linear map between two complexes over `n + 1` variables that commutes with the operators
`m ↦ x_i m - m x_i` of the first `n` variables commutes with the Koszul differentials of the
first variables. -/
theorem IsThetaHom.koszulDInit_compLeft_init {g : M.carrier →ₗ[k] M'.carrier}
    (hg : IsThetaHom (M.restrictVariables (Fin.last n).succAbove)
      (M'.restrictVariables (Fin.last n).succAbove) p q g)
    (c : Finset (Fin n) → M.carrier) :
    M'.koszulDInit (LinearMap.compLeft g (Finset (Fin n)) c) =
      LinearMap.compLeft g (Finset (Fin n)) (M.koszulDInit c) :=
  hg.koszulD_compLeft c

end ThetaHom


section Cochain

variable (M : BimoduleComplex k (n + 1))

/-- The values on the sets that contain the last variable of a Koszul cochain of tridegree
`(a, j, b)` form a Koszul cochain of the other variables, of tridegree `(a + 2, j - 1, b)`. -/
theorem restrictLast_mem_hochschildCochain {a j b : ℤ} {φ : Finset (Fin (n + 1)) → M.carrier}
    (hφ : φ ∈ M.hochschildCochain a j b) :
    restrictLast k M.carrier φ ∈
      (M.restrictVariables (Fin.last n).succAbove).hochschildCochain (a + 2) (j - 1) b := by
  intro J
  rw [restrictLast_apply]
  refine ⟨?_, fun hJ => (hφ _).2 ?_⟩
  · have h := (hφ (insert (Fin.last n) (J.map (Fin.last n).succAboveEmb))).1
    have e : a + 2 + 2 * (j - 1) = a + 2 * j := by ring
    rw [e]
    exact h
  · rw [Finset.card_insert_of_notMem (last_notMem_map J), Finset.card_map]
    intro h
    apply hJ
    push_cast at h
    omega

/-- A Koszul cochain of the first variables, placed on the sets that do not contain the last
variable, is a Koszul cochain of the same tridegree. -/
theorem inRest_mem_hochschildCochain {a j b : ℤ} {c : Finset (Fin n) → M.carrier}
    (hc : c ∈ (M.restrictVariables (Fin.last n).succAbove).hochschildCochain a j b) :
    inRest k M.carrier c ∈ M.hochschildCochain a j b := by
  intro I
  by_cases h : Fin.last n ∈ I
  · rw [inRest_apply_of_mem h]
    exact ⟨zero_mem _, fun _ => rfl⟩
  · rw [inRest_apply_of_notMem h]
    refine ⟨(hc _).1, fun hI => (hc _).2 ?_⟩
    rwa [card_filter_succAbove_of_notMem h]

/-- A Koszul cochain of the first variables of tridegree `(a + 2, j - 1, b)`, placed on the sets
that contain the last variable, is a Koszul cochain of tridegree `(a, j, b)`. -/
theorem inLast_mem_hochschildCochain {a j b : ℤ} {c : Finset (Fin n) → M.carrier}
    (hc : c ∈ (M.restrictVariables (Fin.last n).succAbove).hochschildCochain (a + 2) (j - 1) b) :
    inLast k M.carrier c ∈ M.hochschildCochain a j b := by
  intro I
  by_cases h : Fin.last n ∈ I
  · rw [inLast_apply_of_mem h]
    refine ⟨?_, fun hI => (hc _).2 ?_⟩
    · have h1 := (hc (Finset.univ.filter fun i => (Fin.last n).succAbove i ∈ I)).1
      have e : a + 2 + 2 * (j - 1) = a + 2 * j := by ring
      rw [e] at h1
      exact h1
    · have h2 := card_filter_succAbove_of_mem h
      intro h3
      apply hI
      rw [← h2]
      push_cast
      omega
  · rw [inLast_apply_of_notMem h]
    exact ⟨zero_mem _, fun _ => rfl⟩

end Cochain

end BimoduleComplex

end Soergel
