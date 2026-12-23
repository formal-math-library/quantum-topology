/-
The structure of the l-centre: basis, independence of the word, stability under the braid group.
-/
import Canon.Lemmas.QuantumGroup.DCK.CenterPos
import Canon.Lemmas.RootSystem.LongestRotation
import Canon.Lemmas.QuantumGroup.RMatrix.LongestBraid

/-!
# The `l`-centre of the specialised form

At a primitive `l`-th root of unity, `l > 1` odd and prime to every `d_i`:

## Main results

* `Uq.lCenter_eq_range_latticeHom`: for a longest word `Z₀` is spanned by the monomials with all
  exponents divisible by `l`, that is, it is the image of the monoid algebra of the indices.
* `Uq.exists_algEquiv_lCenter`: `Z₀` is that monoid algebra.
* `Uq.exists_basis_over_lCenter`: `U_ζ` is free over `Z₀` on the monomials with exponents below
  `l`.
* `Uq.lCenter_le_of_isLongestWord`, `Uq.lCenter_eq_of_isLongestWord`: `Z₀` does not depend on
  the longest word.
* `Uq.map_braidSpec_lCenter`: the braid automorphisms map `Z₀` onto itself.
-/

noncomputable section

open Finsupp LeadingExponent

namespace QuantumGroup

/-- Powers of a product of two elements that commute up to a nonzero scalar. -/
theorem exists_mul_pow_eq_smul {k A : Type*} [Field k] [Ring A] [Algebra k A] {x m : A} {a : k}
    (ha : a ≠ 0) (h : m * x = a • (x * m)) (n : ℕ) :
    ∃ c : k, c ≠ 0 ∧ (x * m) ^ n = c • (x ^ n * m ^ n) := by
  have hpow : ∀ j : ℕ, m ^ j * x = a ^ j • (x * m ^ j) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_succ, ← pow_succ']
  induction n with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    refine ⟨c * a ^ n, mul_ne_zero hc (pow_ne_zero n ha), ?_⟩
    rw [pow_succ, e, smul_mul_assoc, mul_assoc, ← mul_assoc (m ^ n), hpow, smul_mul_assoc,
      mul_smul_comm, smul_smul, pow_succ, pow_succ m, mul_assoc x, mul_assoc (x ^ n)]

namespace Uq

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] {C : CartanDatum I}
  {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
include hC hl hodd hd hζ

omit hl hodd hd hζ in
/-- The monomial with a single positive exponent. -/
theorem specMonomial_single_pos (hgood : IsGoodValue C ζ) {w : List I} (hw : C.IsLongestWord w)
    (r : Fin w.length) (n : ℕ) :
    specMonomial hC hgood hw (0, 0, Pi.single r n) =
      deConciniKacSpecialization.posRootVector k C ζ w r ^ n := by
  rw [specMonomial_eq_mul hC hgood hw, ← specHom_K hgood, K_zero, map_one, mul_one,
    List.prod_eq_one (by simp), map_one, one_mul,
    OrderedMonomial.prod_ofFn_eq_of_ne _ r fun s hs => by rw [Pi.single_eq_of_ne hs, pow_zero],
    Pi.single_eq_same]

omit hl hodd hd hζ in
/-- The monomial with a single negative exponent. -/
theorem specMonomial_single_neg (hgood : IsGoodValue C ζ) {w : List I} (hw : C.IsLongestWord w)
    (r : Fin w.length) (n : ℕ) :
    specMonomial hC hgood hw (Pi.single r n, 0, 0) =
      chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r) ^ n := by
  rw [specMonomial_eq_mul hC hgood hw, ← specHom_K hgood, K_zero, map_one, mul_one,
    List.prod_eq_one (l := List.ofFn fun s => _ ^ (0 : Fin w.length → ℕ) s) (by simp), mul_one,
    OrderedMonomial.prod_ofFn_eq_of_ne _ r fun s hs => by rw [Pi.single_eq_of_ne hs, pow_zero],
    Pi.single_eq_same, map_pow]

omit hl hodd hd hζ in
/-- The monomial of a torus element. -/
theorem specMonomial_torus (hgood : IsGoodValue C ζ) {w : List I} (hw : C.IsLongestWord w)
    (μ : I →₀ ℤ) :
    specMonomial hC hgood hw (0, μ, 0) =
      deConciniKacSpecialization.K k C ζ μ := by
  rw [specMonomial_eq_mul hC hgood hw, List.prod_eq_one (by simp), map_one, one_mul, mul_one]

omit [Fintype I] hC hl hodd hd hζ in
/-- The generators of `Z₀` lie in it. -/
theorem rootVector_pow_mem_lCenter_self (w : List I) (r : Fin w.length) :
    deConciniKacSpecialization.posRootVector k C ζ w r ^ l ∈
        deConciniKacSpecialization.lCenter k C ζ w l ∧
      deConciniKacSpecialization.negRootVector k C ζ w r ^ l ∈
        deConciniKacSpecialization.lCenter k C ζ w l :=
  ⟨Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨r, rfl⟩))),
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨r, rfl⟩)))⟩

omit hl hodd hd hζ in
/-- **`Z₀` of a longest word is the image of the monoid algebra of the indices.** -/
theorem lCenter_eq_range_latticeHom [NeZero l] (hgood : IsGoodValue C ζ) {w : List I}
    (hw : C.IsLongestWord w)
    (b : Module.Basis ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) k
      (deConciniKacSpecialization k C ζ))
    (hb : ⇑b = specMonomial hC hgood hw)
    (hlat : IsCentralLattice b l (dckClass l w) (dckRep l w) (dckDiv l w)) :
    deConciniKacSpecialization.lCenter k C ζ w l = hlat.latticeHom.range := by
  have hmem : ∀ s, specMonomial hC hgood hw (l • s) ∈ hlat.latticeHom.range := fun s =>
    ⟨AddMonoidAlgebra.single s 1, by
      rw [← hb]; exact (hlat.latticeHom_single s 1).trans (one_smul k _)⟩
  refine le_antisymm (Algebra.adjoin_le ?_) fun z hz => ?_
  · rintro _ (((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · have := hmem (0, 0, Pi.single r 1)
      rwa [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, ← Pi.single_smul, smul_eq_mul,
        mul_one, specMonomial_single_pos hC hgood hw] at this
    · obtain ⟨c, -, e⟩ := exists_negRootVector_eq_smul hC hgood w r
      have := hmem (Pi.single r 1, 0, 0)
      rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, ← Pi.single_smul, smul_eq_mul,
        mul_one, specMonomial_single_neg hC hgood hw] at this
      show deConciniKacSpecialization.negRootVector k C ζ w r ^ l ∈ _
      rw [e, smul_pow]
      exact Subalgebra.smul_mem _ this _
    · have := hmem (0, single i 1, 0)
      simp only [Prod.smul_mk, smul_zero, smul_single, nsmul_eq_mul, mul_one] at this
      rwa [specMonomial_torus hC hgood hw] at this
    · have := hmem (0, single i (-1), 0)
      simp only [Prod.smul_mk, smul_zero, smul_single, nsmul_eq_mul, mul_neg, mul_one] at this
      rwa [specMonomial_torus hC hgood hw] at this
  · rw [← Subalgebra.mem_toSubmodule, hlat.range_latticeHom] at hz
    refine (Submodule.span_le (p := Subalgebra.toSubmodule
      (deConciniKacSpecialization.lCenter k C ζ w l))).mpr ?_ hz
    rintro _ ⟨⟨a, μ, c⟩, rfl⟩
    show b (l • (a, μ, c)) ∈ deConciniKacSpecialization.lCenter k C ζ w l
    rw [hb, Prod.smul_mk, Prod.smul_mk, specMonomial_eq_mul hC hgood hw, map_list_prod,
      List.map_ofFn]
    refine mul_mem (mul_mem (list_prod_mem fun y hy => ?_) ?_) (list_prod_mem fun y hy => ?_)
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hy
      obtain ⟨c, hc, e⟩ := exists_negRootVector_eq_smul hC hgood w r
      rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_pow, pow_mul]
      refine pow_mem ?_ _
      have h1 : chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l =
          (c ^ l)⁻¹ • deConciniKacSpecialization.negRootVector k C ζ w r ^ l := by
        rw [e, smul_pow, inv_smul_smul₀ (pow_ne_zero l hc)]
      rw [h1]
      exact Subalgebra.smul_mem _ (rootVector_pow_mem_lCenter_self w r).2 _
    · rw [← natCast_zsmul]
      exact K_smul_mem_lCenter hgood w μ
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hy
      rw [Pi.smul_apply, smul_eq_mul, pow_mul]
      exact pow_mem (rootVector_pow_mem_lCenter_self w r).1 _

/-- **`Z₀` is the monoid algebra of the indices**: a polynomial algebra in the `E_β ^ l` and
`F_β ^ l` tensored with Laurent polynomials in the `K_i ^ l`, with the monomials of exponents
divisible by `l` as basis. -/
theorem exists_algEquiv_lCenter {w : List I} (hw : C.IsLongestWord w) :
    ∃ e : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ≃ₐ[k]
        deConciniKacSpecialization.lCenter k C ζ w l,
      ∀ s a, (e (AddMonoidAlgebra.single s a) :
        deConciniKacSpecialization k C ζ) = a •
          specMonomial hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hw (l • s) := by
  have : NeZero l := ⟨by omega⟩
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hgood hw
  have hlat := isCentralLattice_specMonomial hC hl hodd hd hζ hgood hw b hb
  refine ⟨(AlgEquiv.ofInjective hlat.latticeHom hlat.latticeHom_injective).trans
    (Subalgebra.equivOfEq _ _
      (lCenter_eq_range_latticeHom hC hgood hw b hb hlat).symm), fun s a => ?_⟩
  rw [← hb]
  exact hlat.latticeHom_single s a

/-- **`U_ζ` is free over `Z₀`** on the monomials with all exponents below `l`. -/
theorem exists_basis_over_lCenter [NeZero l] {w : List I} (hw : C.IsLongestWord w) :
    ∃ e : Module.Basis ((Fin w.length → ZMod l) × (I → ZMod l) × (Fin w.length → ZMod l))
        (deConciniKacSpecialization.lCenter k C ζ w l)
        (deConciniKacSpecialization k C ζ),
      ⇑e = fun g => specMonomial hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hw
        (dckRep l w g) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hgood hw
  have hlat := isCentralLattice_specMonomial hC hl hodd hd hζ hgood hw b hb
  rw [← hb]
  exact hlat.exists_basis_range _
    (lCenter_eq_range_latticeHom hC hgood hw b hb hlat)

/-- The `l`-th power of a root vector of a reduced word lies in `Z₀` of every longest word, and
so does that of its opposite. -/
theorem rootVector_pow_mem_lCenter {v w : List I} (hv : C.IsReducedWord v)
    (hw : C.IsLongestWord w) (r : Fin v.length) :
    deConciniKacSpecialization.posRootVector k C ζ v r ^ l ∈
        deConciniKacSpecialization.lCenter k C ζ w l ∧
      deConciniKacSpecialization.negRootVector k C ζ v r ^ l ∈
        deConciniKacSpecialization.lCenter k C ζ w l := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have hcen := lCenter_le_center hC hl hodd hd hζ v
  have hE := posRootVector_mem_adjoin_E hC hgood hv r
  refine ⟨Algebra.adjoin_mono ?_ (mem_adjoin_posRootVector_pow hC hl hodd hd hζ hw
    (hcen (rootVector_pow_mem_lCenter_self v r).1) (pow_mem hE _)),
    Algebra.adjoin_mono ?_ (mem_adjoin_negRootVector_pow hC hl hodd hd hζ hw
    (hcen (rootVector_pow_mem_lCenter_self v r).2) (pow_mem ?_ _))⟩
  · exact fun x hx => Or.inl (Or.inl (Or.inl hx))
  · exact fun x hx => Or.inl (Or.inl (Or.inr hx))
  · obtain ⟨c, -, e⟩ := exists_negRootVector_eq_smul hC hgood v r
    rw [e]
    refine Subalgebra.smul_mem _ ?_ c
    have h1 : chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ v r) ∈
        (Algebra.adjoin k (Set.range (deConciniKacSpecialization.E k C
          ζ))).map (chevalleySpec k C ζ) := ⟨_, hE, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h1
    convert h1 using 3
    exact funext fun i => (chevalleySpec_E i).symm

/-- `Z₀` of any reduced word is contained in that of a longest word. -/
theorem lCenter_le_of_isLongestWord {v w : List I} (hv : C.IsReducedWord v)
    (hw : C.IsLongestWord w) :
    deConciniKacSpecialization.lCenter k C ζ v l ≤
      deConciniKacSpecialization.lCenter k C ζ w l := by
  refine Algebra.adjoin_le ?_
  rintro _ (((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact (rootVector_pow_mem_lCenter hC hl hodd hd hζ hv hw r).1
  · exact (rootVector_pow_mem_lCenter hC hl hodd hd hζ hv hw r).2
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

/-- **`Z₀` does not depend on the longest word.** -/
theorem lCenter_eq_of_isLongestWord {v w : List I} (hv : C.IsLongestWord v)
    (hw : C.IsLongestWord w) :
    deConciniKacSpecialization.lCenter k C ζ v l =
      deConciniKacSpecialization.lCenter k C ζ w l :=
  le_antisymm (lCenter_le_of_isLongestWord hC hl hodd hd hζ hv.1 hw)
    (lCenter_le_of_isLongestWord hC hl hodd hd hζ hw.1 hv)

omit hl hodd hd hζ in
/-- The braid automorphism `T_i` on the generators of index `i` and on the torus. -/
theorem braidSpec_self_values (hgood : IsGoodValue C ζ) (i : I) :
    braidSpec hC hgood i (deConciniKacSpecialization.E k C ζ i) =
        -(deConciniKacSpecialization.F k C ζ i *
          deConciniKacSpecialization.K k C ζ (single i 1)) ∧
      braidSpec hC hgood i (deConciniKacSpecialization.F k C ζ i) =
        -(deConciniKacSpecialization.K k C ζ (single i (-1)) *
          deConciniKacSpecialization.E k C ζ i) ∧
      ∀ μ, braidSpec hC hgood i (deConciniKacSpecialization.K k C ζ μ) =
        deConciniKacSpecialization.K k C ζ
          (C.rootLatticeReflection i μ) := by
  refine ⟨?_, ?_, fun μ => ?_⟩
  · rw [← dckLocalMk_localE, braidSpec_mk, ← dckLocalMk_localF, ← dckLocalMk_localK, ← map_mul,
      ← map_neg]
    refine congrArg _ (Subtype.ext ?_)
    show braid _ _ _ _ _ (E _ _ _ _) = _
    rw [braid_E, braidE, if_pos rfl]
    rfl
  · rw [← dckLocalMk_localF, braidSpec_mk, ← dckLocalMk_localK, ← dckLocalMk_localE, ← map_mul,
      ← map_neg]
    refine congrArg _ (Subtype.ext ?_)
    show braid _ _ _ _ _ (F _ _ _ _) = _
    rw [braid_F, braidF, if_pos rfl]
    rfl
  · rw [← dckLocalMk_localK, braidSpec_mk, ← dckLocalMk_localK]
    exact congrArg _ (Subtype.ext (braid_K hC genericParameter_not_root i μ))

omit hl hodd hd hζ in
/-- In `U_ζ` the last root vectors of the rotation of a longest word are multiples of the
generators of the first letter. -/
theorem exists_rootVector_last_eq_smul (hgood : IsGoodValue C ζ) {i j : I} {u : List I}
    (hi : C.IsReducedWord (i :: u)) (hu : C.IsReducedWord (u ++ [j]))
    (hj : C.wordProd u (single j 1) = single i 1) :
    ∃ d e : k,
      deConciniKacSpecialization.posRootVector k C ζ (u ++ [j]) ⟨u.length, by simp⟩ =
          d • deConciniKacSpecialization.E k C ζ i ∧
        deConciniKacSpecialization.negRootVector k C ζ (u ++ [j]) ⟨u.length, by simp⟩ =
          e • deConciniKacSpecialization.F k C ζ i := by
  set r : Fin (u ++ [j]).length := ⟨u.length, by simp⟩ with hr
  have htake : (u ++ [j]).take r = u := by simp [hr]
  have hget : (u ++ [j]).get r = j := by simp [hr]
  obtain ⟨x, hx, hx'⟩ := (specRootVector_eq hgood hC (u ++ [j]) r).1
  obtain ⟨c, -, hc⟩ := exists_braidWord_E_eq_smul (k := RatFunc k) (q := genericParameter k) hC
    genericParameter_not_root hu hj
  have hxE : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      c • E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i := by
    rw [hx, (rootVector_eq_foldr_braid hC (genericParameter_not_root (k := k)) _ r).1, htake,
      hget, ← hc, braidWord_eq_foldr]
    rfl
  have hxpos : c • E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i ∈
      dckPos (regularAt k (ζ : k)) (genericParameter k) C := by
    refine mem_dckPos_of_mem_posPart (isFormRing_regularAt hgood)
      (by rw [← hxE]; exact Subalgebra.mem_restrictScalars k |>.mp x.2) ?_
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin
      (s := Set.range (E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) ⟨i, rfl⟩) _
  have hsingle : OrderedMonomial.monoInc
      (E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
      (braidHomFamily hC (genericParameter_not_root (k := k))) [i]
      (Pi.single (0 : Fin 1) 1) =
      E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i :=
    OrderedMonomial.monoInc_single _ _ [i] (0 : Fin 1)
  obtain ⟨s, hs⟩ := coeff_mem_range_of_mem_dckPos (isFormRing_regularAt hgood) hC
    genericParameter_not_root (u := [i]) (CartanDatum.IsReducedWord.of_append_left C hi)
    (Finsupp.single (Pi.single (0 : Fin 1) 1) c)
    (by rw [linearCombination_single, hsingle]; exact hxpos) (Pi.single (0 : Fin 1) 1)
  rw [Finsupp.single_eq_same] at hs
  have hsE : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      (s : RatFunc k) • E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) i := by
    rw [hxE, show (s : RatFunc k) = c from hs]
  have hpos : deConciniKacSpecialization.posRootVector k C ζ (u ++ [j]) r =
      evalAt k (ζ : k) s • deConciniKacSpecialization.E k C ζ i := by
    rw [← hx', ← dckLocalMk_localE, ← dckLocalMk_smul s (localE C ζ i) (hsE ▸ x.2)]
    exact congrArg _ (Subtype.ext hsE)
  obtain ⟨e, -, he⟩ := exists_negRootVector_eq_smul hC hgood (u ++ [j]) r
  exact ⟨_, _, hpos, by rw [he, hpos, map_smul, chevalleySpec_E, smul_smul]⟩

/-- **The braid automorphisms map `Z₀` onto itself.** -/
theorem map_braidSpec_lCenter (hgood : IsGoodValue C ζ) {w : List I} (hw : C.IsLongestWord w)
    (i : I) :
    (deConciniKacSpecialization.lCenter k C ζ w l).map (braidSpec hC hgood i).toAlgHom =
      deConciniKacSpecialization.lCenter k C ζ w l := by
  obtain ⟨u, hiu⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_cons C hw i
  obtain ⟨j, hv, hj⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_concat C hiu
  set Z := deConciniKacSpecialization.lCenter k C ζ w l with hZ
  set T := braidSpec hC hgood i
  obtain ⟨hTE, hTF, hTK⟩ := braidSpec_self_values hC hgood i
  have hr : ∀ r : Fin u.length,
      T (deConciniKacSpecialization.posRootVector k C ζ (u ++ [j]) ⟨r, by simp⟩) =
          deConciniKacSpecialization.posRootVector k C ζ (i :: u) r.succ ∧
        T (deConciniKacSpecialization.negRootVector k C ζ (u ++ [j]) ⟨r, by simp⟩) =
          deConciniKacSpecialization.negRootVector k C ζ (i :: u) r.succ := by
    intro r
    rw [(specRootVector_eq_foldr hgood hC _ _).1, (specRootVector_eq_foldr hgood hC _ _).2,
      (specRootVector_eq_foldr hgood hC _ _).1, (specRootVector_eq_foldr hgood hC _ _).2]
    simp [List.take_append_of_le_length r.2.le, List.getElem_append_left r.2]
    exact ⟨rfl, rfl⟩
  obtain ⟨d, e, hd', he'⟩ := exists_rootVector_last_eq_smul hC hgood hiu.1 hv.1 hj
  -- the `l`-th powers of the generators of index `i`
  have hK : ∀ n : ℤ, deConciniKacSpecialization.K k C ζ
      (single i ((l : ℤ) * n)) ∈ Z := fun n => by
    rw [← smul_eq_mul, ← smul_single]
    exact K_smul_mem_lCenter hgood w _
  have hEF : deConciniKacSpecialization.E k C ζ i ^ l ∈ Z ∧
      deConciniKacSpecialization.F k C ζ i ^ l ∈ Z := by
    have h0 : ∀ (h : 0 < (i :: u).length), _ := fun h =>
      rootVector_pow_mem_lCenter hC hl hodd hd hζ hiu.1 hw ⟨0, h⟩
    obtain ⟨h1, h2⟩ := h0 (Nat.succ_pos _)
    rw [(specRootVector_eq_foldr hgood hC _ _).1] at h1
    rw [(specRootVector_eq_foldr hgood hC _ _).2] at h2
    exact ⟨h1, h2⟩
  have hKpow : ∀ n : ℤ, deConciniKacSpecialization.K k C ζ (single i n) ^ l
      = deConciniKacSpecialization.K k C ζ (single i ((l : ℤ) * n)) := by
    intro n
    rw [← specHom_K hgood, ← map_pow, ← K_nsmul, specHom_K, smul_single, nsmul_eq_mul]
  have hTEl : ∃ c : k, c ≠ 0 ∧
      T (deConciniKacSpecialization.E k C ζ i ^ l) = c •
        (deConciniKacSpecialization.F k C ζ i ^ l *
          deConciniKacSpecialization.K k C ζ (single i ((l : ℤ) * 1))) := by
    obtain ⟨a, ha⟩ : ∃ a : kˣ, deConciniKacSpecialization.K k C ζ
        (single i 1) * deConciniKacSpecialization.F k C ζ i = (a : k) •
        (deConciniKacSpecialization.F k C ζ i *
          deConciniKacSpecialization.K k C ζ (single i 1)) := by
      refine ⟨ζ ^ (-(RootDatum.rootLattice C).pairing i (single i 1)), ?_⟩
      rw [← specHom_K hgood, ← specHom_F hgood, ← map_mul, ← map_mul, K_mul_F, map_smul]
    obtain ⟨c, hc, e⟩ := exists_mul_pow_eq_smul a.ne_zero ha l
    refine ⟨(-1) ^ l * c, mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc, ?_⟩
    rw [map_pow, hTE, ← neg_one_smul k, smul_pow, e, smul_smul, hKpow]
  have hTFl : ∃ c : k, c ≠ 0 ∧
      T (deConciniKacSpecialization.F k C ζ i ^ l) = c •
        (deConciniKacSpecialization.K k C ζ (single i ((l : ℤ) * -1)) *
          deConciniKacSpecialization.E k C ζ i ^ l) := by
    obtain ⟨a, ha⟩ : ∃ a : kˣ, deConciniKacSpecialization.K k C ζ
        (single i (-1)) * deConciniKacSpecialization.E k C ζ i = (a : k) •
        (deConciniKacSpecialization.E k C ζ i *
          deConciniKacSpecialization.K k C ζ (single i (-1))) := by
      refine ⟨ζ ^ (RootDatum.rootLattice C).pairing i (single i (-1)), ?_⟩
      rw [← specHom_K hgood, ← specHom_E hgood, ← map_mul, ← map_mul, K_mul_E, map_smul]
    have ha' : deConciniKacSpecialization.E k C ζ i *
        deConciniKacSpecialization.K k C ζ (single i (-1)) =
        ((a⁻¹ : kˣ) : k) • (deConciniKacSpecialization.K k C ζ
          (single i (-1)) * deConciniKacSpecialization.E k C ζ i) := by
      rw [ha, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    obtain ⟨c, hc, e⟩ := exists_mul_pow_eq_smul (a⁻¹).ne_zero ha' l
    refine ⟨(-1) ^ l * c, mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc, ?_⟩
    rw [map_pow, hTF, ← neg_one_smul k, smul_pow, e, smul_smul, hKpow]
  refine le_antisymm ?_ ?_
  · rw [hZ, lCenter_eq_of_isLongestWord hC hl hodd hd hζ hw hv,
      deConciniKacSpecialization.lCenter, AlgHom.map_adjoin, ← deConciniKacSpecialization.lCenter,
      ← lCenter_eq_of_isLongestWord hC hl hodd hd hζ hw hv, ← hZ]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, (((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨i', rfl⟩) | ⟨i', rfl⟩), rfl⟩
    all_goals change T _ ∈ Z
    all_goals dsimp only
    · by_cases hru : (r : ℕ) < u.length
      · rw [map_pow, (hr ⟨r, hru⟩).1]
        exact (rootVector_pow_mem_lCenter hC hl hodd hd hζ hiu.1 hw _).1
      · have er : r = ⟨u.length, by simp⟩ := Fin.ext (by have := r.2; simp at this ⊢; omega)
        obtain ⟨c, -, hc⟩ := hTEl
        rw [er, hd', smul_pow, map_smul, hc]
        exact Z.smul_mem (Z.smul_mem (mul_mem hEF.2 (hK 1)) _) _
    · by_cases hru : (r : ℕ) < u.length
      · rw [map_pow, (hr ⟨r, hru⟩).2]
        exact (rootVector_pow_mem_lCenter hC hl hodd hd hζ hiu.1 hw _).2
      · have er : r = ⟨u.length, by simp⟩ := Fin.ext (by have := r.2; simp at this ⊢; omega)
        obtain ⟨c, -, hc⟩ := hTFl
        rw [er, he', smul_pow, map_smul, hc]
        exact Z.smul_mem (Z.smul_mem (mul_mem (hK (-1)) hEF.1) _) _
    · rw [hTK, ← mul_one (l : ℤ), ← smul_eq_mul, ← smul_single, map_zsmul]
      exact K_smul_mem_lCenter hgood w _
    · rw [hTK, ← mul_one (l : ℤ), ← mul_neg, ← smul_eq_mul, ← smul_single, map_zsmul]
      exact K_smul_mem_lCenter hgood w _
  · conv_lhs => rw [hZ, lCenter_eq_of_isLongestWord hC hl hodd hd hζ hw hiu]
    refine Algebra.adjoin_le ?_
    set TZ := Z.map T.toAlgHom
    have hmem : ∀ x ∈ Z, T x ∈ TZ := fun x hx => ⟨x, hx, rfl⟩
    have hKT : ∀ ν : I →₀ ℤ, deConciniKacSpecialization.K k C ζ
        ((l : ℤ) • ν) ∈ TZ := fun ν => by
      have := hmem _ (K_smul_mem_lCenter hgood w (C.rootLatticeReflection i ν) (l := l))
      rwa [hTK, map_zsmul, ← AddMonoidHom.comp_apply (C.rootLatticeReflection i),
        C.rootLatticeReflection_comp_self, AddMonoidHom.id_apply] at this
    rintro _ (((⟨r, rfl⟩ | ⟨r, rfl⟩) | ⟨i', rfl⟩) | ⟨i', rfl⟩)
    · change Fin (u.length + 1) at r
      cases r using Fin.cases with
      | succ r =>
        dsimp only [SetLike.mem_coe]
        rw [← (hr r).1, ← map_pow]
        exact hmem _ (rootVector_pow_mem_lCenter hC hl hodd hd hζ hv.1 hw _).1
      | zero =>
        obtain ⟨c, hc0, hc⟩ := hTFl
        have h1 := TZ.smul_mem (mul_mem (hKT (single i 1)) (hmem _ hEF.2)) c⁻¹
        rw [smul_single, hc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc0, one_smul, ← mul_assoc,
          ← specHom_K hgood, ← specHom_K hgood, ← map_mul, K_mul_K, ← single_add, smul_eq_mul,
          ← mul_add, add_neg_cancel, mul_zero, single_zero, K_zero, map_one, one_mul] at h1
        show deConciniKacSpecialization.posRootVector k C ζ (i :: u) _ ^ l ∈ TZ
        rw [(specRootVector_eq_foldr hgood hC _ _).1]
        exact h1
    · change Fin (u.length + 1) at r
      cases r using Fin.cases with
      | succ r =>
        dsimp only [SetLike.mem_coe]
        rw [← (hr r).2, ← map_pow]
        exact hmem _ (rootVector_pow_mem_lCenter hC hl hodd hd hζ hv.1 hw _).2
      | zero =>
        obtain ⟨c, hc0, hc⟩ := hTEl
        have h1 := TZ.smul_mem (mul_mem (hmem _ hEF.1) (hKT (single i (-1)))) c⁻¹
        rw [smul_single, hc, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc0, one_smul, mul_assoc,
          ← specHom_K hgood, ← specHom_K hgood, ← map_mul, K_mul_K, ← single_add, smul_eq_mul,
          ← mul_add, add_neg_cancel, mul_zero, single_zero, K_zero, map_one, mul_one] at h1
        show deConciniKacSpecialization.negRootVector k C ζ (i :: u) _ ^ l ∈ TZ
        rw [(specRootVector_eq_foldr hgood hC _ _).2]
        exact h1
    · have := hKT (single i' 1)
      rwa [smul_single, smul_eq_mul, mul_one] at this
    · have := hKT (single i' (-1))
      rwa [smul_single, smul_eq_mul, mul_neg, mul_one] at this

end Uq

end QuantumGroup
