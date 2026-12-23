import Canon.Lemmas.FurtherTheory.OblomkovRozansky.DescentQuotient
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FreeInvariants
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictDescent
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.TorusInvariantClasses
import Canon.Lemmas.OblomkovRozansky.PushInvariants
import Canon.Lemmas.OblomkovRozansky.StrongTrivialisation
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.CochainDescent
import Canon.MatrixFactorization.Equivariant.PotentialEq
import Canon.MatrixFactorization.Equivariant.Strict
import Canon.MatrixFactorization.Equivariant.Tensor
import Canon.OblomkovRozansky.ClosureInvariants

/-!
# Tests of the descent to the quotient of the triples by the Borel subgroup

For any space `S` with a map `π` to the triples `(X, Y, v)`:

* The vectors fixed by `B` are the cochains of the radical with values in the factorization itself,
  invariant under the torus, with the total differential and parity of the latter.  Their cycles
  modulo their boundaries are the torus invariant classes of these cochains.  On a product of two
  factorizations of opposite potentials the differential is `d_ce` plus those of both factors.
* If `B` acts freely, with a map to `B`, there are no higher derived invariants; the functions on
  `B` itself give the constants.  On a point the root of `GL₂` has only higher ones.
* The functions of the triples act at `(b, z)` through the triple `b π(z)`.
* The complex is the derived quotient of the convolution, on `B × S`, pushed forward to the triples.
  A strictly equivariant factorization gives its push-forward.

On the triples themselves this is the descent to the free flag Hilbert scheme.

On the points `((X, Y, v), Y')` of the closure:

* For `GL₁` a character gives the functions of the triples, with the translation twisted by that
  character; for a non-trivial character the constant cochain is not invariant.
* For `GL₂` the cochain `b₀₁ b₁₁⁻¹` is invariant under the torus and not under the radical: its
  differential is a non-zero odd one-form, and a left translation shifts it by a constant.
* For the Koszul factorization `[xᵢᵢ - xⱼⱼ, 0]` the differential multiplies the constants of even
  degree by `xᵢᵢ - xⱼⱼ`.
* The constant cochain of the trivial character is fixed by the whole group and even.
* The structure sheaf gives the regular maps from the triples `(X, Y, v)` to the polynomials in
  `Y'`.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization

namespace OblomkovRozansky.ClosureInvariantsSanity

open FreeTriple (functions vecEntry evalAt)

variable {n : ℕ}

/-! ### The spaces -/

/-- For the points `((X, Y, v), Y')` the product with `B` is the space of the closure. -/
theorem productSpace_restrictedSpace : productSpace (restrictedSpace n) = closureSpace n :=
  rfl

theorem movedTriple_eq_moved (z : (closureSpace n).Point) :
    movedTriple (restrictedTripleMap n) z = moved z :=
  rfl

/-- On these points `invariantComplex` is the descended complex. -/
theorem invariantComplex_value (P : MixedFactorization (restrictedSpace n) fun _ => 0) :
    invariantComplex P = descendedComplex (restrictedTripleMap n) P :=
  rfl

/-! ### Any space over the triples -/

section Derived

open FurtherTheory

section General

variable {S : BorelSpace Unit unitFunctions n 1} (π : TripleMap S)
  {P : MixedFactorization S fun _ => 0}

/-- The functions of the triples act at the point `(b, z)` through the triple `b π(z)`. -/
theorem smul_value (f : functions n) (m : (descendedComplex π P).carrier) (T : Finset (Root n 1))
    (b : borelSubgroup n) (z : S.Point) :
    (f • m : (descendedComplex π P).carrier).1 T (b, z) =
      (f : FreeTriple n → ℂ) ((((), fun _ => b, 1) : EquivGroup Unit n 1) • π.1 z) • m.1 T (b, z) :=
  rfl

/-- The differential and the parity are those of the derived invariants of `P` on `B × S`. -/
theorem derivedInvariants_value (m : (descendedComplex π P).carrier) :
    ((descendedComplex π P).differential m).1 =
        ((derivedInvariants (F := 0) (productPullback P)).2 ⟨m.1, m.2.1⟩).1 ∧
      ((descendedComplex π P).sign m).1 =
        ((derivedInvariants (F := 0) (productPullback P)).1 ⟨m.1, m.2.1⟩).1 :=
  ⟨rfl, rfl⟩

end General

/-! ### The vectors fixed by `B` -/

section Fixed

variable {S : BorelSpace Unit unitFunctions n 1}

theorem comap_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (g : Finset (Root n 1) → S.Point → W) (T : Finset (Root n 1)) (z : (productSpace S).Point) :
    (productSnd S).comap g T z = g T z.2 := by
  have hT : T.map (Root.mapCopy (productSnd S).copies) = T := by
    ext a
    simp [Root.mapCopy, productSnd]
  have e := congrFun (Forms.comap_apply_map (e := Root.mapCopy (productSnd S).copies)
    (productSnd S).toFun g T) z
  rwa [hT] at e

theorem comp_one_mem {a : (productSpace S).Point → ℂ} (ha : a ∈ productRing S) :
    (fun y : S.Point => a ((1 : borelSubgroup n), y)) ∈ S.ring :=
  comp_productRing_mem (f := fun y : S.Point => ((1 : borelSubgroup n), y))
    (fun i j => Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val i j))
    (fun i => Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val i i)⁻¹) (fun _ h => h) ha

variable (π : TripleMap S) (P : MixedFactorization S fun _ => 0)

theorem rep_translation_value (c : borelSubgroup n) (m : invariantCochains (productPullback P)) :
    ((descendedComplex π P).rep ((), fun _ => c, 1) m : invariantCochains (productPullback P)).1 =
      translateCochain c m.1 := by
  show (productSpace S).formRep _ (scalingStrong n ((), fun _ => c, 1)) (translateCochain c m.1) = _
  rw [show scalingStrong n ((), fun _ => c, 1) = 1 from rfl, BorelSpace.formRep_one]

/-- **The vectors fixed by `B` are the cochains of the radical with values in the factorization,
invariant under the torus.** -/
theorem fixed_iff_cochain (m : invariantCochains (productPullback P)) :
    (∀ c : borelSubgroup n, (descendedComplex π P).rep ((), fun _ => c, 1) m = m) ↔
      ∃ g ∈ S.cochains P.carrier, (∀ t, S.formRep P.rep ((), t, 1) g = g) ∧
        m.1 = (productSnd S).comap g := by
  constructor
  · intro h
    have hm : ∀ T (z : (productSpace S).Point), m.1 T z = m.1 T ((1 : borelSubgroup n), z.2) :=
      fun T z => by
        have e := congrFun (congrFun ((rep_translation_value π P z.1 m).symm.trans
          (congrArg Subtype.val (h z.1))) T) z
        refine e.symm.trans (congrArg (m.1 T) (Prod.ext ?_ rfl))
        exact inv_mul_cancel z.1
    refine ⟨fun T y => m.1 T ((1 : borelSubgroup n), y),
      fun T => comp_mem_regularMaps (fun y : S.Point => ((1 : borelSubgroup n), y))
        (fun _ => comp_one_mem) (m.2.1 T),
      fun t => funext fun T => funext fun y => ?_,
      funext fun T => funext fun z => (hm T z).trans (comap_apply
        (fun T (y : S.Point) => m.1 T ((1 : borelSubgroup n), y)) T z).symm⟩
    have e := congrFun (congrFun (m.2.2 t) T) ((1 : borelSubgroup n), y)
    refine Eq.trans ?_ e
    exact (congrArg (fun v => (monomialWeight Unit T ((), t, 1) : ℂ) •
      P.rep (strongIncl Unit n 1 ((), t, 1)) v)
        (hm T ((strongIncl Unit n 1 ((), t, 1))⁻¹ •
          (show (productSpace S).Point from ((1 : borelSubgroup n), y))))).symm
  · rintro ⟨g, -, -, hg⟩ c
    refine Subtype.ext ((rep_translation_value π P c m).trans ?_)
    funext T z
    show m.1 T (translatePoint c⁻¹ z) = m.1 T z
    rw [hg, comap_apply, comap_apply]
    rfl

variable {P}

/-- On them the differential is the total one of the factorization and the parity is shifted by
the degree of the form. -/
theorem differential_on_fixed (m : invariantCochains (productPullback P))
    {g : Finset (Root n 1) → S.Point → P.carrier} (hg : g ∈ S.cochains P.carrier)
    (e : m.1 = (productSnd S).comap g) :
    ((descendedComplex π P).differential m : invariantCochains (productPullback P)).1 =
        (productSnd S).comap (P.total g) ∧
      ((descendedComplex π P).sign m : invariantCochains (productPullback P)).1 =
        (productSnd S).comap (Forms.totalSign P.sign g) := by
  refine ⟨?_, funext fun T => funext fun z => ?_⟩
  · show (productPullback P).total m.1 = _
    rw [e]
    exact (productSnd S).comap_totalOp P.rational P.sign P.diff hg
  · show Forms.totalSign P.sign m.1 T z = _
    rw [comap_apply, e]
    exact congrArg (fun v => (-1 : ℂ) ^ T.card • P.sign v) (comap_apply g T z)

/-- **The product of two factorizations of opposite potentials**, such as those of a braid and of
the identity braid: on the exterior products fixed by `B` the differential is `d_ce` plus the
differentials of both factors, each with its corrections. -/
theorem product_value {W W' : S.Point → ℂ} (hW : ∀ z, (W + W') z = 0)
    (X : MixedFactorization S W) (Y : MixedFactorization S W')
    (x : S.cochains X.carrier) (y : S.cochains Y.carrier) :
    let Z := EquivariantFactorization.ofPotentialEqObj hW (EquivariantFactorization.tensorObj X Y)
    ∀ m : invariantCochains (productPullback Z),
      m.1 = (productSnd S).comap (Forms.tensor X.sign x.1 y.1) →
      ((descendedComplex π Z).differential m : invariantCochains (productPullback Z)).1 =
        (productSnd S).comap (Forms.tensor X.sign (X.total x.1) y.1 +
          Forms.tensor X.sign (Forms.totalSign X.sign x.1) (Y.total y.1)) :=
  fun m e => (differential_on_fixed π m (BorelSpace.tensor_mem_cochains x.2 y.2) e).1.trans
    (congrArg (productSnd S).comap (EquivariantFactorization.totalOp_tensor X Y x.2 y.2))

/-- An invariant cochain of the radical as an element fixed by `B`. -/
theorem exists_fixed_of_invariant {g : Finset (Root n 1) → S.Point → P.carrier}
    (hg : g ∈ S.cochains P.carrier) (hinv : ∀ t, S.formRep P.rep ((), t, 1) g = g) :
    ∃ m : invariantCochains (productPullback P),
      (∀ c : borelSubgroup n, (descendedComplex π P).rep ((), fun _ => c, 1) m = m) ∧
        m.1 = (productSnd S).comap g := by
  have hm : (productSnd S).comap g ∈ invariantCochains (productPullback P) :=
    ⟨(productSnd S).comap_mem_cochains hg, fun t =>
      ((productSnd S).comap_formRep P.rep ((), t, 1) g).trans
        (congrArg (productSnd S).comap (hinv t))⟩
  exact ⟨⟨_, hm⟩, (fixed_iff_cochain π P ⟨_, hm⟩).2 ⟨g, hg, hinv, rfl⟩, rfl⟩

/-- Every class of the cochains of the radical that is invariant under the torus is that of a
cycle of the complex fixed by `B`. -/
theorem invariant_class_has_fixed_cycle {g : Finset (Root n 1) → S.Point → P.carrier}
    (hg : g ∈ S.cochains P.carrier) (hz : P.total g = 0)
    (hclass : ∀ t, ∃ h ∈ S.cochains P.carrier, S.formRep P.rep ((), t, 1) g - g = P.total h) :
    ∃ m : invariantCochains (productPullback P),
      (∀ c : borelSubgroup n, (descendedComplex π P).rep ((), fun _ => c, 1) m = m) ∧
        (descendedComplex π P).differential m = 0 ∧
        ∃ h ∈ S.cochains P.carrier, m.1 = (productSnd S).comap (g - P.total h) := by
  obtain ⟨g', hg', h, hh, hinv, e⟩ :=
    exists_invariant_cycle_of_invariant_class P hg hclass
  obtain ⟨m, hfix, hm⟩ := exists_fixed_of_invariant π hg' hinv
  have hcyc : P.total g' = 0 := by
    have e' := congrArg P.total (show g = g' + P.total h by rw [← e]; abel)
    rw [P.total_add hg' (P.total_mem_cochains hh), hz] at e'
    refine Eq.trans ?_ e'.symm
    refine (add_zero _).symm.trans (congrArg (fun v => P.total g' + v) ?_)
    exact ((P.total_total h hh).trans (funext fun T => funext fun z => zero_smul ℂ _)).symm
  refine ⟨m, hfix, Subtype.ext ((differential_on_fixed π m hg' hm).1.trans ?_), h, hh,
    hm.trans (congrArg (productSnd S).comap (show g' = g - P.total h by rw [← e]; abel))⟩
  rw [hcyc]
  exact funext fun T => funext fun z => comap_apply 0 T z

/-- An element fixed by `B` that is the boundary of some cochain of the radical is the boundary
of an element fixed by `B`. -/
theorem fixed_boundary (m : invariantCochains (productPullback P))
    (hm : ∀ c : borelSubgroup n, (descendedComplex π P).rep ((), fun _ => c, 1) m = m)
    {h : Finset (Root n 1) → S.Point → P.carrier} (hh : h ∈ S.cochains P.carrier)
    (e : m.1 = (productSnd S).comap (P.total h)) :
    ∃ m' : invariantCochains (productPullback P),
      (∀ c : borelSubgroup n, (descendedComplex π P).rep ((), fun _ => c, 1) m' = m') ∧
        (descendedComplex π P).differential m' = m := by
  obtain ⟨g, hg, hinv, eg⟩ := (fixed_iff_cochain π P m).1 hm
  have he : g = P.total h := funext fun T => funext fun y => by
    have := congrFun (congrFun (eg.symm.trans e) T) ((1 : borelSubgroup n), y)
    exact ((comap_apply g T ((1 : borelSubgroup n), y)).symm.trans this).trans
      (comap_apply (P.total h) T ((1 : borelSubgroup n), y))
  obtain ⟨h', hh', hinv', e'⟩ := exists_invariant_primitive P hh he hinv
  obtain ⟨m', hfix, hm'⟩ := exists_fixed_of_invariant π hh' hinv'
  refine ⟨m', hfix, Subtype.ext ((differential_on_fixed π m' hh' hm').1.trans ?_)⟩
  rw [e', ← eg]

end Fixed

/-! ### Free actions -/

section Free

variable {S : BorelSpace Unit unitFunctions n 1} (π : TripleMap S) {W : Type} [AddCommGroup W]
  [Module ℂ W] {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ)

theorem comap_injective {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : Finset (Root n 1) → S.Point → V} (h : (productSnd S).comap f = (productSnd S).comap g) :
    f = g := funext fun T => funext fun y =>
  ((comap_apply f T ((1 : borelSubgroup n), y)).symm.trans (congrFun (congrFun h T) _)).trans
    (comap_apply g T _)

/-- If `B` acts freely, with an equivariant map to `B`, then the cycles fixed by `B` in the derived
invariants of a trivial bundle with fibre `W` are, up to boundaries, the equivariant maps to
`W`. -/
theorem free_value (β : BorelSpace.Morphism S (rightTranslations n))
    (m : invariantCochains (productPullback (zeroFactorization S hρ)))
    (hm : ∀ c : borelSubgroup n,
      (descendedComplex π (zeroFactorization S hρ)).rep ((), fun _ => c, 1) m = m)
    (hd : (descendedComplex π (zeroFactorization S hρ)).differential m = 0) :
    ∃! f : S.Point → W, f ∈ equivariantMaps S ρ ∧
      ∃ m' k : invariantCochains (productPullback (zeroFactorization S hρ)),
        (∀ c : borelSubgroup n,
          (descendedComplex π (zeroFactorization S hρ)).rep ((), fun _ => c, 1) m' = m') ∧
        k.1 = (productSnd S).comap (Forms.single ∅ f) ∧
        (descendedComplex π (zeroFactorization S hρ)).differential m' = m - k := by
  obtain ⟨g, hg, ht, e⟩ := (fixed_iff_cochain π _ m).1 hm
  have hce : S.ce ρ g = 0 := by
    refine (total_zeroFactorization hρ g).symm.trans (comap_injective ?_)
    refine (differential_on_fixed π m hg e).1.symm.trans ((congrArg Subtype.val hd).trans ?_)
    exact funext fun T => funext fun z =>
      (comap_apply (0 : Finset (Root n 1) → S.Point → W) T z).symm
  obtain ⟨f, ⟨hf, y, hy, hty, ey⟩, hu⟩ := existsUnique_equivariantMaps β hρ hg ht hce
  refine ⟨f, ⟨hf, ?_⟩, ?_⟩
  · obtain ⟨hf₀, hft, -⟩ := (mem_equivariantMaps_iff hρ).1 hf
    obtain ⟨m', hm', em'⟩ := exists_fixed_of_invariant π (P := zeroFactorization S hρ) hy hty
    obtain ⟨k, -, ek⟩ := exists_fixed_of_invariant π (P := zeroFactorization S hρ)
      (BorelSpace.single_mem_cochains ∅ hf₀) hft
    refine ⟨m', k, hm', ek, Subtype.ext ((differential_on_fixed π m' hy em').1.trans ?_)⟩
    refine (congrArg (productSnd S).comap ((total_zeroFactorization hρ y).trans ey)).trans ?_
    exact ((productSnd S).comap_sub _ _).trans (congrArg₂ (· - ·) e ek).symm
  · rintro f' ⟨hf', m', k, hm', ek, ed⟩
    obtain ⟨y', hy', hty', ey'⟩ := (fixed_iff_cochain π _ m').1 hm'
    refine hu f' ⟨hf', y', hy', hty', comap_injective ?_⟩
    refine (congrArg (productSnd S).comap (total_zeroFactorization hρ y').symm).trans ?_
    refine (differential_on_fixed π m' hy' ey').1.symm.trans ((congrArg Subtype.val ed).trans ?_)
    exact (congrArg₂ (· - ·) e ek).trans ((productSnd S).comap_sub _ _).symm

end Free

/-- The triple of zeros. -/
def origin (n : ℕ) : FreeTriple n :=
  ⟨0, 0, 0, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem smul_origin (h : EquivGroup Unit n 1) : h • origin n = origin n := by
  refine FreeTriple.ext ?_ ?_ ?_
  · show FreeTriple.pairFactor h 0 • conj (FreeTriple.matrixPart h) (origin n).pair 0 = 0
    simp [conj, FreeTriple.pair, origin]
  · show FreeTriple.pairFactor h 1 • conj (FreeTriple.matrixPart h) (origin n).pair 1 = 0
    simp [conj, FreeTriple.pair, origin]
  · simp [FreeTriple.v_smul, origin]

/-- The map to the triple of zeros. -/
abbrev originMap (S : BorelSpace Unit unitFunctions n 1) : TripleMap S :=
  ⟨⟨fun _ => origin n, fun _ _ => (smul_origin _).symm⟩,
    fun a _ => Subalgebra.algebraMap_mem _ (a (origin n))⟩

/-- The functions on `B`, as a factorization of zero. -/
abbrev borelFunctions (n : ℕ) : MixedFactorization (rightTranslations n) fun _ => 0 :=
  zeroFactorization (rightTranslations n) (ρ := (1 : Representation ℂ (EquivGroup Unit n 1) ℂ))
    isRationalRep_trivial

/-- The derived invariants of the functions on `B` are the constants. -/
theorem borelFunctions_value (m : invariantCochains (productPullback (borelFunctions n))) :
    let D := descendedComplex (originMap _) (borelFunctions n)
    (∀ b : borelSubgroup n, D.rep ((), fun _ => b, 1) m = m) → D.differential m = 0 →
    ∃! c : ℂ, ∃ m' k : invariantCochains (productPullback (borelFunctions n)),
      (∀ b : borelSubgroup n, D.rep ((), fun _ => b, 1) m' = m') ∧
      k.1 = (productSnd (rightTranslations n)).comap (Forms.single ∅ fun _ => c) ∧
      D.differential m' = m - k := by
  intro D hm hd
  let β : BorelSpace.Morphism (rightTranslations n) (rightTranslations n) :=
    { toFun := id
      copies := RelEmbedding.refl _
      regular := fun _ h => h
      map_smul := fun _ _ => rfl }
  obtain ⟨f, ⟨hf, h⟩, hu⟩ := free_value (originMap _) isRationalRep_trivial β m hm hd
  have hf' : f = fun _ => f (1 : borelSubgroup n) := funext fun b : borelSubgroup n => by
    refine Eq.trans (congrArg f ?_) (hf.2 b⁻¹ (1 : borelSubgroup n))
    show b = 1 * (b⁻¹)⁻¹
    rw [inv_inv, one_mul]
  rw [hf'] at h
  exact ⟨f (1 : borelSubgroup n), h, fun c h' => congrFun
    (hu (fun _ => c) ⟨⟨const_mem_regularMaps c, fun _ _ => rfl⟩, h'⟩) (1 : borelSubgroup n)⟩

/-! ### The derived quotient in the convolution -/

section Convolution

variable {S : BorelSpace Unit unitFunctions n 1} (π : TripleMap S)
  {P : MixedFactorization S fun _ => 0}

/-- The complex is the derived quotient of the convolution: the factorization is pulled back to
`B × S`, pushed forward along `(b, z) ↦ b z` with the derived quotient by the second copy of `B`,
and then pushed forward to the triples. -/
theorem convolution_value :
    Nonempty (pushedComplex π (strictObj P) (isStrict_strictObj P) ≅ descendedComplex π P) :=
  ⟨quotientIso π⟩

/-- The complex of a strictly equivariant factorization is its push-forward to the triples. -/
theorem strict_value (hP : ∀ T, T ≠ ∅ → P.diff T = 0) (hs : IsStrict P.rep P.rep 1 P.diff) :
    Nonempty ((stableQuasiIsos n).Q.obj (pushedComplex π P hs) ≅
      (stableQuasiIsos n).Q.obj (descendedComplex π P)) :=
  nonempty_pushedComplex_iso π hP hs

/-- Homotopy equivalent factorizations have the same complex in the derived category. -/
theorem homotopy_value {P' : MixedFactorization S fun _ => 0}
    (e : (⟨P⟩ : LargeHomotopyCategory (split := false) S fun _ => 0) ≅ ⟨P'⟩) :
    Nonempty ((stableQuasiIsos n).Q.obj (descendedComplex π P) ≅
      (stableQuasiIsos n).Q.obj (descendedComplex π P')) :=
  ⟨(FurtherNotions.cochainDescent π).mapIso e⟩

end Convolution

/-- On the triples this is the descent to the free flag Hilbert scheme. -/
theorem triples_value (P : MixedFactorization (freeTripleSpace n) fun _ => 0) :
    Nonempty ((descent n).obj P ≅ descendedComplex (identityMap n) P) :=
  nonempty_descent_iso_descendedComplex P

/-- In the derived category it is the value of `derivedDescent`. -/
theorem derivedDescent_value (P : MixedFactorization (freeTripleSpace n) fun _ => 0) :
    Nonempty ((derivedDescent n).obj ((CategoryTheory.Quotient.functor _).obj P) ≅
      (stableQuasiIsos n).Q.obj (descendedComplex (identityMap n) P)) :=
  ⟨(FurtherNotions.derivedDescentIso n).app _⟩

end Derived

/-! ### Characters -/

/-- A character, as a representation on `ℂ`. -/
def characterRep (χ : EquivGroup Unit n 1 →* ℂˣ) : Representation ℂ (EquivGroup Unit n 1) ℂ where
  toFun h := (χ h : ℂ) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := LinearMap.ext fun v => by simp; ring

/-- A character without roots, as a factorization of zero. -/
def characterObj (χ : EquivGroup Unit n 1 →* ℂˣ)
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing unitFunctions n 1)
    (hroot : ∀ a t, χ (rootSubgroup a t) = 1) :
    MixedFactorization (restrictedSpace n) fun _ => 0 :=
  EquivariantFactorization.ofStrict (restrictedSpace n) _
    (W := ℂ) (characterRep χ)
    (fun v => smul_vec_mem_regularMaps hχ v) LinearMap.id (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun a t _ _ => by simp [characterRep, hroot]) (fun _ _ => by simp)

theorem characterObj_diff {χ : EquivGroup Unit n 1 →* ℂˣ} {hχ} {hroot} :
    (characterObj χ hχ hroot).diff = 0 := by
  funext U y
  show Forms.single ∅ (fun _ => (0 : ℂ →ₗ[ℂ] ℂ)) U y = 0
  by_cases hU : U = ∅ <;> simp [Forms.single, hU]

/-- The trivial character. -/
abbrev trivialObj (n : ℕ) : MixedFactorization (restrictedSpace n) fun _ => 0 :=
  characterObj 1 (Subalgebra.one_mem _) fun _ _ => rfl

/-- The character `λ` of the scaling. -/
def lambdaCharacter (n : ℕ) : EquivGroup Unit n 1 →* ℂˣ where
  toFun h := h.2.2.1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The factorization of the character `λ`. -/
abbrev lambdaObj (n : ℕ) : MixedFactorization (restrictedSpace n) fun _ => 0 :=
  characterObj (lambdaCharacter n) (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)))
    fun _ _ => rfl

/-- The forms of a section, with values in `ℂ`. -/
def sectionForm {χ : EquivGroup Unit n 1 →* ℂˣ} {hχ} {hroot}
    (m : invariantSections (characterObj χ hχ hroot)) :
    Finset (Root n 1) → (closureSpace n).Point → ℂ :=
  m.1

/-- The forms of an element of the complex of a character, with values in `ℂ`. -/
def elementForm {χ : EquivGroup Unit n 1 →* ℂˣ} {hχ} {hroot}
    (m : (invariantComplex (characterObj χ hχ hroot)).carrier) :
    Finset (Root n 1) → (closureSpace n).Point → ℂ :=
  sectionForm m

theorem mem_invariant_single {χ : EquivGroup Unit n 1 →* ℂˣ} {hχ} {hroot}
    {f : (closureSpace n).Point → ℂ} (hf : f ∈ closureRing n)
    (hinv : ∀ t z, (χ (strongIncl Unit n 1 ((), t, 1)) : ℂ) *
      f ((strongIncl Unit n 1 ((), t, 1))⁻¹ • z) = f z) :
    (Forms.single ∅ f : Finset (Root n 1) → (closureSpace n).Point → ℂ) ∈
      invariantSections (characterObj χ hχ hroot) := by
  refine ⟨BorelSpace.single_mem_cochains _ (regularMaps_complex.2 hf), fun t => ?_⟩
  funext T z
  show (monomialWeight Unit T ((), t, 1) : ℂ) •
    ((χ (strongIncl Unit n 1 ((), t, 1)) : ℂ) *
      Forms.single ∅ f T ((strongIncl Unit n 1 ((), t, 1))⁻¹ • z)) = _
  by_cases hT : T = ∅
  · subst hT
    simp [Forms.single_apply_self, monomialWeight_empty, hinv]
  · simp [Forms.single_apply_ne hT]

/-- The constant section of the trivial character. -/
def oneSection (n : ℕ) : invariantSections (trivialObj n) :=
  ⟨(Forms.single ∅ fun _ => 1 : Finset (Root n 1) → (closureSpace n).Point → ℂ),
    mem_invariant_single (f := fun _ => 1) (Subalgebra.one_mem _) fun _ _ => mul_one (1 : ℂ)⟩

/-- The constant belongs to the complex of the trivial character. -/
theorem constant_invariant : ∃ m : (invariantComplex (trivialObj n)).carrier,
    elementForm m = Forms.single ∅ fun _ => 1 :=
  ⟨oneSection n, rfl⟩

/-- A function of the triples multiplies the constant by its value at the triple `b (X, Y, v)`. -/
theorem functions_act_through_moved (f : functions n) (z : (closureSpace n).Point) :
    elementForm (f • (oneSection n : (invariantComplex (trivialObj n)).carrier)) ∅ z =
      (f : FreeTriple n → ℂ) (moved z) := by
  show (f : FreeTriple n → ℂ) (moved z) *
    Forms.single ∅ (fun _ => (1 : ℂ)) (∅ : Finset (Root n 1)) z = _
  simp [Forms.single_apply_self]

theorem diff_eq_zero (χ : EquivGroup Unit n 1 →* ℂˣ) (hχ) (hroot) :
    (elementPullback (characterObj χ hχ hroot)).diff = 0 := by
  funext T z
  show (forgetElement n).comap (characterObj χ hχ hroot).diff T z = 0
  rw [characterObj_diff]
  by_cases hT : ∃ U : Finset (Root n 1), T = U.map (Root.mapCopy (forgetElement n).copies)
  · obtain ⟨U, rfl⟩ := hT
    simp only [BorelSpace.Morphism.comap, Forms.comap_apply_map]
    rfl
  · push Not at hT
    simp only [BorelSpace.Morphism.comap, Forms.comap_apply_of_forall_ne _ _ hT]
    rfl

theorem total_apply {χ : EquivGroup Unit n 1 →* ℂˣ} {hχ} {hroot}
    (m : Finset (Root n 1) → (closureSpace n).Point → ℂ) :
    ((elementPullback (characterObj χ hχ hroot)).total m :
        Finset (Root n 1) → (closureSpace n).Point → ℂ) =
      (closureSpace n).ceOn
        ((characterRep χ).comp (restrictHom Unit n (forgetElement n).copies)) Finset.univ m := by
  show _ + (closureSpace n).act _ _ _ _ = _
  rw [diff_eq_zero]
  refine (congrArg (fun y => _ + y) (BorelSpace.zero_act _)).trans ?_
  exact add_zero _

theorem constant_cycle : (invariantComplex (trivialObj n)).differential (oneSection n) = 0 := by
  refine Subtype.ext ((total_apply (χ := 1) (Forms.single ∅ fun _ => (1 : ℂ))).trans ?_)
  refine (BorelSpace.ceOn_single_empty _).trans ?_
  refine Finset.sum_eq_zero fun a _ => ?_
  have e : (closureSpace n).lie
      ((characterRep (1 : EquivGroup Unit n 1 →* ℂˣ)).comp
        (restrictHom Unit n (forgetElement n).copies)) a
      (fun _ => (1 : ℂ)) = 0 := by
    refine (congrArg curveDeriv (funext fun t => funext fun z => ?_ :
      (fun t => (closureSpace n).mapRep ((characterRep (1 : EquivGroup Unit n 1 →* ℂˣ)).comp
        (restrictHom Unit n (forgetElement n).copies))
        (rootSubgroup a t) (fun _ => (1 : ℂ))) = fun _ _ => (1 : ℂ))).trans (curveDeriv_const _)
    exact one_mul (1 : ℂ)
  rw [e]
  funext T z
  simp [Forms.ext_apply, Forms.single]

/-! ### Two strands -/

/-- The root of `GL₂`. -/
def root : Root 2 1 :=
  ⟨0, 0, 1, by decide⟩

/-- The cochain `b₀₁ b₁₁⁻¹`. -/
def ratio (z : (closureSpace 2).Point) : ℂ :=
  (z.b : GL (Fin 2) ℂ).val 0 1 * ((z.b : GL (Fin 2) ℂ).val 1 1)⁻¹

theorem b_smul (h : EquivGroup Unit n 1) (z : (closureSpace n).Point) :
    (h • z).b = z.b * (h.2.1 0)⁻¹ :=
  rfl

theorem coe_smul_inv_b (h : EquivGroup Unit n 1) (z : (closureSpace n).Point) :
    ((h⁻¹ • z).b : GL (Fin n) ℂ).val =
      (z.b : GL (Fin n) ℂ).val * (h.2.1 0 : GL (Fin n) ℂ).val := by
  show ((z.b * ((h⁻¹).2.1 0)⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val = _
  simp

/-- `b₀₁ b₁₁⁻¹` is invariant under the torus. -/
def ratioSection : invariantSections (trivialObj 2) :=
  ⟨(Forms.single ∅ ratio : Finset (Root 2 1) → (closureSpace 2).Point → ℂ), mem_invariant_single
    (mul_mem (b_mem_closureRing 0 1) (bInv_mem_closureRing 1)) fun t z => by
      show (1 : ℂ) * ratio _ = ratio z
      rw [one_mul, ratio, coe_smul_inv_b]
      simp [ratio, Matrix.mul_apply, strongIncl, Fin.sum_univ_two, mul_comm, mul_left_comm]
      field_simp⟩

/-- A point over a triple with `b = 1`. -/
def unitPoint (p : FreeTriple n) : (closureSpace n).Point :=
  (1, (p, ⟨0, fun _ _ _ => rfl⟩))

theorem lie_ratio : (closureSpace 2).lie
    ((characterRep (1 : EquivGroup Unit 2 1 →* ℂˣ)).comp
      (restrictHom Unit 2 (forgetElement 2).copies)) root ratio
    (unitPoint (origin 2)) = (1 : ℂ) := by
  have e : (fun t => (closureSpace 2).mapRep
      ((characterRep (1 : EquivGroup Unit 2 1 →* ℂˣ)).comp
        (restrictHom Unit 2 (forgetElement 2).copies))
      (rootSubgroup root t) ratio) =
      (fun _ => ratio) + fun t => t • fun z : (closureSpace 2).Point =>
        (z.b : GL (Fin 2) ℂ).val 0 0 * ((z.b : GL (Fin 2) ℂ).val 1 1)⁻¹ := by
    funext t z
    have hb : (z.b : GL (Fin 2) ℂ).val 1 0 = 0 := z.b.2 (show (0 : Fin 2) < 1 by decide)
    show (1 : ℂ) * ratio ((rootSubgroup root t)⁻¹ • z) = ratio z + t * _
    rw [one_mul, ratio, ratio, coe_smul_inv_b]
    simp [rootSubgroup, root, Matrix.mul_apply, Fin.sum_univ_two, transvection, hb]
    ring
  have h : (closureSpace 2).lie ((characterRep (1 : EquivGroup Unit 2 1 →* ℂˣ)).comp
      (restrictHom Unit 2 (forgetElement 2).copies)) root ratio =
      fun z : (closureSpace 2).Point =>
        (z.b : GL (Fin 2) ℂ).val 0 0 * ((z.b : GL (Fin 2) ℂ).val 1 1)⁻¹ := by
    unfold BorelSpace.lie
    rw [e]
    exact curveDeriv_eq fun φ => by
      simpa using (hasDerivAt_mul_const (x := (0 : ℂ)) (φ _)).const_add (φ ratio)
  rw [h]
  show (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * ((1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1)⁻¹ = 1
  simp

theorem ratio_differential_value :
    elementForm ((invariantComplex (trivialObj 2)).differential ratioSection) {root}
      (unitPoint (origin 2)) = 1 := by
  show ((elementPullback (trivialObj 2)).total _ :
    Finset (Root 2 1) → (closureSpace 2).Point → ℂ) {root} _ = _
  refine (congrFun (congrFun (total_apply (χ := 1) (Forms.single ∅ ratio)) {root}) _).trans ?_
  rw [BorelSpace.ceOn_single_empty, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single root]
  · simp [Forms.ext_apply, Forms.single_apply_self, lie_ratio]
    rfl
  · intro a _ ha
    simp [Forms.ext_apply, ha]
  · simp [root]

/-- The invariants of the torus alone are not the derived invariants. -/
theorem ratio_not_cycle : (invariantComplex (trivialObj 2)).differential ratioSection ≠ 0 := by
  intro h
  have e := ratio_differential_value
  rw [h] at e
  exact zero_ne_one (α := ℂ) e

theorem exists_not_cycle : ∃ m, (invariantComplex (trivialObj 2)).differential m ≠ 0 :=
  ⟨ratioSection, ratio_not_cycle⟩

theorem one_form_odd :
    elementForm ((invariantComplex (trivialObj 2)).sign
      ((invariantComplex (trivialObj 2)).differential ratioSection)) {root}
        (unitPoint (origin 2)) = -1 := by
  show (-1 : ℂ) ^ ({root} : Finset (Root 2 1)).card *
    elementForm ((invariantComplex (trivialObj 2)).differential ratioSection) {root} _ = _
  rw [ratio_differential_value, Finset.card_singleton, pow_one, mul_one]

theorem rep_value {χ : EquivGroup Unit n 1 →* ℂˣ} {hχ} {hroot}
    (m : invariantSections (characterObj χ hχ hroot)) (h : EquivGroup Unit n 1)
    (z : (closureSpace n).Point) :
    elementForm ((invariantComplex (characterObj χ hχ hroot)).rep h m) ∅ z =
      (monomialWeight Unit (∅ : Finset (Root n 1)) (scalingStrong n h) : ℂ) *
        ((χ (strongIncl Unit n 1 (scalingStrong n h)) : ℂ) * sectionForm m ∅
          (leftTranslate (h.2.1 0)⁻¹ ((strongIncl Unit n 1 (scalingStrong n h))⁻¹ • z))) :=
  rfl

theorem sectionForm_ratioSection : sectionForm ratioSection = Forms.single ∅ ratio :=
  rfl

/-- The action evaluates at the left translate of `b` by the inverse. -/
theorem translate_value (c : borelSubgroup 2) :
    elementForm ((invariantComplex (trivialObj 2)).rep ((), fun _ => c, 1) ratioSection) ∅
      (unitPoint (origin 2)) =
        (c⁻¹ : GL (Fin 2) ℂ).val 0 1 * ((c⁻¹ : GL (Fin 2) ℂ).val 1 1)⁻¹ := by
  rw [rep_value, sectionForm_ratioSection, monomialWeight_empty, MonoidHom.one_apply,
    MonoidHom.one_apply, Units.val_one, one_mul, one_mul, Forms.single_apply_self,
    strongIncl_scalingStrong]
  have e : (leftTranslate c⁻¹ ((scalingPart 2 ((), fun _ => c, 1))⁻¹ •
      unitPoint (origin 2))).b = c⁻¹ := by
    show c⁻¹ * _ = c⁻¹
    rw [b_smul]
    simp [scalingPart, unitPoint]
  rw [ratio, e]
  rfl

theorem left_translation :
    elementForm ((invariantComplex (trivialObj 2)).rep
      ((), fun _ => borelTransvection (0 : Fin 2) 1 (by decide) 1, 1) ratioSection) ∅
      (unitPoint (origin 2)) = -1 := by
  rw [translate_value]
  show transvection (0 : Fin 2) 1 (-(1 : ℂ)) 0 1 *
    (transvection (0 : Fin 2) 1 (-(1 : ℂ)) 1 1)⁻¹ = _
  simp [transvection]

/-! ### A point -/

/-- The root of `GL₂`, as a character of `B`. -/
def rootCharacter : EquivGroup Unit 2 1 →* ℂˣ where
  toFun h := borelEntry 0 (h.2.1 0) * (borelEntry 1 (h.2.1 0))⁻¹
  map_one' := by
    show borelEntry 0 (1 : borelSubgroup 2) * (borelEntry 1 (1 : borelSubgroup 2))⁻¹ = 1
    rw [map_one, map_one, inv_one, one_mul]
  map_mul' g h := by
    show borelEntry 0 (g.2.1 0 * h.2.1 0) * (borelEntry 1 (g.2.1 0 * h.2.1 0))⁻¹ = _
    rw [map_mul, map_mul, mul_inv, mul_mul_mul_comm]

theorem isRationalRep_rootCharacter : IsRationalRep unitFunctions (characterRep rootCharacter) :=
  fun v => smul_vec_mem_regularMaps (a := fun h : EquivGroup Unit 2 1 => (rootCharacter h : ℂ))
    (mul_mem (s := equivGroupRing unitFunctions 2 1)
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 0), rfl⟩))))
      (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, 1), rfl⟩)))) v

/-- That character on the point. -/
abbrev rootObj : MixedFactorization (trivialSpace 2) fun _ => 0 :=
  FurtherTheory.zeroFactorization (trivialSpace 2) isRationalRep_rootCharacter

theorem eq_root (a : Root 2 1) : a = root := by
  obtain ⟨k, i, j, h⟩ := a
  obtain ⟨rfl, rfl, rfl⟩ : k = 0 ∧ i = 0 ∧ j = 1 := ⟨Subsingleton.elim _ _, by omega, by omega⟩
  rfl

open FurtherTheory in
/-- **The derived invariants are more than the invariants.**  On a point those of the root of `GL₂`
are a line of odd cycles. -/
theorem point_value : let D := descendedComplex (originMap _) rootObj
    ∃ m : D.carrier, m ≠ 0 ∧ D.sign m = -m ∧ D.differential m = 0 ∧
      ∀ m' : D.carrier, (∀ b : borelSubgroup 2, D.rep ((), fun _ => b, 1) m' = m') ↔
        ∃ c : ℂ, m' = c • m := by
  let ξ : Finset (Root 2 1) → (trivialSpace 2).Point → ℂ := Forms.single {root} fun _ => 1
  have hξ : ξ ∈ (trivialSpace 2).cochains ℂ := mem_cochains_trivialSpace ξ
  have hξ₁ : ξ {root} () = 1 := congrFun (Forms.single_apply_self {root} _) ()
  have hT (T : Finset (Root 2 1)) : T = ∅ ∨ T = {root} :=
    or_iff_not_imp_left.2 fun h => Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨Finset.nonempty_iff_ne_empty.2 h, fun a _ => eq_root a⟩
  have hw (t : Fin 1 → Fin 2 → ℂˣ) : (trivialSpace 2).formRep rootObj.rep ((), t, 1) ξ = ξ := by
    funext T z
    show (monomialWeight Unit T ((), t, 1) : ℂ) •
      ((rootCharacter (strongIncl Unit 2 1 ((), t, 1)) : ℂ) * ξ T z) = ξ T z
    by_cases h : T = {root}
    · subst h
      have h₀ := (t 0 0).ne_zero
      have h₁ := (t 0 1).ne_zero
      simp [ξ, Forms.single_apply_self, monomialWeight, rootWeight, root, rootCharacter, borelEntry,
        strongIncl]
      field_simp
    · simp [ξ, Forms.single_apply_ne h]
  obtain ⟨m, hfix, hm⟩ := exists_fixed_of_invariant (originMap _) (P := rootObj) hξ hw
  have hm' (T : Finset (Root 2 1)) (z : (productSpace (trivialSpace 2)).Point) :
      m.1 T z = ξ T z.2 := (congrFun (congrFun hm T) z).trans (comap_apply ξ T z)
  have hd : (trivialSpace 2).ce (characterRep rootCharacter) ξ = 0 := by
    have e := ce_degreePart isRationalRep_rootCharacter hξ 1
    rw [show FurtherTheory.degreePart _ _ 1 ξ = ξ from funext fun T => by
      rw [degreePart_apply]
      rcases hT T with rfl | rfl <;> simp [ξ, Forms.single]] at e
    refine e.trans (funext fun T => ?_)
    rw [degreePart_apply]
    rcases hT T with rfl | rfl <;> simp
  refine ⟨m, fun h => ?_, ?_, ?_, fun m' => ⟨fun h => ?_, ?_⟩⟩
  · have e := hm' {root} ((1 : borelSubgroup 2), ())
    rw [h] at e
    exact one_ne_zero (α := ℂ) (hξ₁.symm.trans e.symm)
  · refine Subtype.ext ((differential_on_fixed (originMap _) m hξ hm).2.trans
      (funext fun T => funext fun z => (comap_apply _ T z).trans ?_))
    refine (show (-1 : ℂ) ^ T.card * ξ T z.2 = -ξ T z.2 from ?_).trans
      (congrArg Neg.neg (hm' T z).symm)
    rcases hT T with rfl | rfl <;> simp [ξ, Forms.single]
  · refine Subtype.ext ((differential_on_fixed (originMap _) m hξ hm).1.trans ?_)
    rw [total_zeroFactorization, hd]
    exact funext fun T => funext fun z => comap_apply _ _ _
  · obtain ⟨(g : Finset (Root 2 1) → (trivialSpace 2).Point → ℂ), -, hg, e⟩ :=
      (fixed_iff_cochain (originMap _) rootObj m').1 h
    refine ⟨g {root} (), Subtype.ext (e.trans
      (funext fun T => funext fun z => (comap_apply g T z).trans ?_))⟩
    refine (show g T z.2 = g {root} () * ξ T z.2 from ?_).trans
      (congrArg (g {root} () * ·) (hm' T z).symm)
    rcases hT T with rfl | rfl
    · have e₀ := congrFun (congrFun (hg fun _ => ![Units.mk0 2 two_ne_zero, 1]) ∅) ()
      change (monomialWeight Unit ∅ _ : ℂ) * ((rootCharacter _ : ℂ) * g ∅ ()) = g ∅ () at e₀
      have h₀ : 2 * g ∅ () = g ∅ () := by
        simpa [monomialWeight_empty, rootCharacter, borelEntry, strongIncl] using e₀
      exact (show g ∅ () = 0 by linear_combination h₀).trans (by simp [ξ, Forms.single])
    · exact ((congrArg (g {root} () * ·) hξ₁).trans (mul_one _)).symm
  · rintro ⟨c, rfl⟩ b
    exact (map_smul ((descendedComplex (originMap _) rootObj).rep ((), fun _ => b, 1)) c m).trans
      (congrArg (c • ·) (hfix b))

/-! ### One strand -/

instance : IsEmpty (Root 1 1) :=
  ⟨fun a => absurd a.row_lt_col (by simp [Subsingleton.elim a.row a.col])⟩

theorem finset_root_one (T : Finset (Root 1 1)) : T = ∅ :=
  Finset.eq_empty_of_isEmpty T

theorem strongIncl_diagonal (b : borelSubgroup 1) :
    (strongIncl Unit 1 1 ((), fun _ i => borelEntry i b, 1)) =
      ((), fun _ => b, 1) := by
  refine Prod.ext rfl (Prod.ext (funext fun _ => Subtype.ext (Units.ext ?_)) rfl)
  ext i j
  rw [Subsingleton.elim j i]
  simp [strongIncl, borelEntry]

variable (χ : EquivGroup Unit 1 1 →* ℂˣ)
  (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing unitFunctions 1 1)
  (hroot : ∀ a t, χ (rootSubgroup a t) = 1)

/-- An invariant section of a character is determined by its values at `b = 1`. -/
theorem section_value (m : invariantSections (characterObj χ hχ hroot))
    (z : (closureSpace 1).Point) :
    sectionForm m ∅ z =
      (((χ (pointElement z))⁻¹ : ℂˣ) : ℂ) * sectionForm m ∅ (unitPoint (moved z)) := by
  have h := congrFun (congrFun (m.2.2 fun _ i => borelEntry i z.b⁻¹) ∅) z
  change (monomialWeight Unit ∅ _ : ℂ) *
    ((χ (strongIncl Unit 1 1 _) : ℂ) * sectionForm m ∅ _) = sectionForm m ∅ z at h
  rw [monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_mul, strongIncl_diagonal] at h
  refine h.symm.trans ?_
  have e1 : (((), fun _ => z.b⁻¹, 1) : EquivGroup Unit 1 1) = (pointElement z)⁻¹ :=
    Prod.ext rfl (Prod.ext rfl inv_one.symm)
  rw [e1, map_inv, inv_inv]
  congr 2
  refine ClosurePoint.ext ?_ (RestrictedPoint.ext rfl ?_)
  · simp [smul_b, pointElement, unitPoint]
  · ext i j
    rw [Subsingleton.elim j i, RestrictedPoint.Y'_strict _ i i le_rfl]
    rfl

/-- The module of functions with the translation twisted by a character. -/
def twistedSheaf : PeriodicComplex 1 where
  carrier := functions 1
  rep :=
    { toFun := fun h => (χ h : ℂ) • functionRep 1 h
      map_one' := by simp
      map_mul' := fun g h => by simp [smul_smul, mul_comm] }
  rational f := smul_mem_regularMaps hχ (isRationalRep_functionRep f)
  rep_smul h f m := by
    show (χ h : ℂ) • functionRep 1 h (f * m) = functionRep 1 h f * ((χ h : ℂ) • functionRep 1 h m)
    rw [functionRep_mul, mul_smul_comm]
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := by simp
  differential_rep _ _ := by simp

theorem comp_unitPoint_mem {a : (closureSpace 1).Point → ℂ} (ha : a ∈ closureRing 1) :
    (fun p => a (unitPoint p)) ∈ functions 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨f, hf, rfl⟩
    · exact Subalgebra.algebraMap_mem _ ((1 : GL (Fin 1) ℂ).val p.1 p.2)
    · exact Subalgebra.algebraMap_mem _ ((1 : GL (Fin 1) ℂ).val i i)⁻¹
    · induction hf using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨g, hg, rfl⟩ | ⟨p, rfl⟩
        · exact hg
        · exact Subalgebra.zero_mem _
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem comp_pointElement_mem {a : EquivGroup Unit n 1 → ℂ}
    (ha : a ∈ equivGroupRing unitFunctions n 1) :
    (fun z => a (pointElement z)) ∈ closureRing n := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨f, -, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · exact Subalgebra.algebraMap_mem _ (f ())
    · exact b_mem_closureRing p.2.1 p.2.2
    · exact bInv_mem_closureRing p.2
    · rcases hy with rfl | rfl | rfl | rfl <;> simp [pointElement, ← Pi.one_def]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem moved_unitPoint (p : FreeTriple n) : moved (unitPoint p) = p := by
  show (((), fun _ => (1 : borelSubgroup n), 1) : EquivGroup Unit n 1) • p = p
  exact one_smul _ p

/-- For `GL₁` the invariant sections of a character are the functions of the triples. -/
def sectionsEquiv : invariantSections (characterObj χ hχ hroot) ≃ₗ[functions 1] functions 1 where
  toFun m := ⟨fun p => sectionForm m ∅ (unitPoint p),
    comp_unitPoint_mem (regularMaps_complex.1 (m.2.1 ∅))⟩
  map_add' _ _ := rfl
  map_smul' f m := Subtype.ext (funext fun p => by
    show (f : FreeTriple 1 → ℂ) (moved (unitPoint p)) * sectionForm m ∅ (unitPoint p) = _
    rw [moved_unitPoint]
    rfl)
  invFun F := ⟨(Forms.single ∅ fun z => (((χ (pointElement z))⁻¹ : ℂˣ) : ℂ) *
      (F : FreeTriple 1 → ℂ) (moved z) : Finset (Root 1 1) → (closureSpace 1).Point → ℂ),
    mem_invariant_single
      (mul_mem (by
        convert comp_pointElement_mem (OblomkovRozansky.inv_mem_equivGroupRing hχ) using 1
        funext z; simp [map_inv]) (moved_mem F.2))
      fun t z => by
        set s := strongIncl Unit 1 1 ((), t, 1)
        have h1 : moved (s⁻¹ • z) = moved z := by
          rw [moved_smul]
          exact one_smul _ _
        have h2 : pointElement (s⁻¹ • z) = pointElement z * s :=
          Prod.ext rfl (Prod.ext (funext fun k => by
            obtain rfl : k = 0 := Subsingleton.elim _ _
            simp [pointElement, smul_b, s, strongIncl]) (one_mul _).symm)
        simp only [h1, h2, map_mul, _root_.mul_inv_rev, Units.val_mul, Units.val_inv_eq_inv_val]
        have := (χ s).ne_zero
        field_simp⟩
  left_inv m := Subtype.ext (funext fun T => funext fun z => by
    obtain rfl := finset_root_one T
    show Forms.single ∅ (fun y => (((χ (pointElement y))⁻¹ : ℂˣ) : ℂ) *
      sectionForm m ∅ (unitPoint (moved y))) (∅ : Finset (Root 1 1)) z = sectionForm m ∅ z
    rw [Forms.single_apply_self, section_value χ hχ hroot m z])
  right_inv F := Subtype.ext (funext fun p => by
    show Forms.single ∅ (fun y => (((χ (pointElement y))⁻¹ : ℂˣ) : ℂ) *
      (F : FreeTriple 1 → ℂ) (moved y)) (∅ : Finset (Root 1 1)) (unitPoint p) = _
    rw [Forms.single_apply_self, moved_unitPoint]
    show (((χ 1)⁻¹ : ℂˣ) : ℂ) * _ = _
    simp)

theorem sectionsEquiv_rep (h : EquivGroup Unit 1 1)
    (m : invariantSections (characterObj χ hχ hroot)) :
    sectionsEquiv χ hχ hroot ((invariantComplex (characterObj χ hχ hroot)).rep h m) =
      (χ h : ℂ) • functionRep 1 h (sectionsEquiv χ hχ hroot m) := by
  refine Subtype.ext (funext fun p => ?_)
  set e : EquivGroup Unit 1 1 := ((), fun _ => h.2.1 0, 1)
  have hh : h = scalingPart 1 h * e :=
    Prod.ext rfl (Prod.ext (funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      simp [scalingPart, e]) (mul_one _).symm)
  show (monomialWeight Unit ∅ _ : ℂ) * ((χ (strongIncl Unit 1 1 (scalingStrong 1 h)) : ℂ) *
      sectionForm m ∅ (leftTranslate (h.2.1 0)⁻¹
        ((strongIncl Unit 1 1 (scalingStrong 1 h))⁻¹ • unitPoint p))) =
    (χ h : ℂ) * sectionForm m ∅ (unitPoint (h⁻¹ • p))
  rw [monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_mul,
    strongIncl_scalingStrong, section_value χ hχ hroot m]
  have hm : moved (leftTranslate (h.2.1 0)⁻¹ ((scalingPart 1 h)⁻¹ • unitPoint p)) = h⁻¹ • p := by
    rw [moved_leftTranslate, ← map_inv, moved_smul, moved_unitPoint, ← mul_smul]
    congr 1
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ?_)
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      simp [scalingPart]
    · simp [scalingPart]
  have hp : pointElement (leftTranslate (h.2.1 0)⁻¹ ((scalingPart 1 h)⁻¹ • unitPoint p)) = e⁻¹ :=
    Prod.ext rfl (Prod.ext (funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      show (h.2.1 0)⁻¹ * _ = (h.2.1 0)⁻¹
      rw [b_smul]
      simp [scalingPart, unitPoint]) inv_one.symm)
  rw [hm, hp, map_inv, inv_inv, ← mul_assoc, ← Units.val_mul, ← map_mul, ← hh]

theorem differential_eq_zero (m : invariantSections (characterObj χ hχ hroot)) :
    (invariantComplex (characterObj χ hχ hroot)).differential m = 0 := by
  refine Subtype.ext ((total_apply (sectionForm m)).trans ?_)
  exact Finset.sum_eq_zero fun a _ => isEmptyElim a

theorem sign_eq_self (m : invariantSections (characterObj χ hχ hroot)) :
    (invariantComplex (characterObj χ hχ hroot)).sign m = m :=
  Subtype.ext (funext fun T => funext fun z => by
    obtain rfl := finset_root_one T
    exact (congrArg (fun c : ℂ => c * sectionForm m ∅ z) (pow_zero (-1 : ℂ))).trans (one_mul _))

/-- For `GL₁` the invariants of a character are the twisted structure sheaf. -/
def characterIso : invariantComplex (characterObj χ hχ hroot) ≅ twistedSheaf χ hχ where
  hom :=
    { linear := (sectionsEquiv χ hχ hroot).toLinearMap
      map_rep := sectionsEquiv_rep χ hχ hroot
      map_sign := fun m => congrArg (sectionsEquiv χ hχ hroot) (sign_eq_self χ hχ hroot m)
      map_differential := fun m => (congrArg (sectionsEquiv χ hχ hroot)
        (differential_eq_zero χ hχ hroot m)).trans (map_zero _) }
  inv :=
    { linear := (sectionsEquiv χ hχ hroot).symm.toLinearMap
      map_rep := fun h F => by
        refine (sectionsEquiv χ hχ hroot).injective ?_
        refine ((sectionsEquiv χ hχ hroot).apply_symm_apply _).trans ?_
        exact ((sectionsEquiv_rep χ hχ hroot h _).trans (congrArg
          (fun G => (χ h : ℂ) • functionRep 1 h G)
            ((sectionsEquiv χ hχ hroot).apply_symm_apply F))).symm
      map_sign := fun F => (sign_eq_self χ hχ hroot _).symm
      map_differential := fun F => (map_zero (sectionsEquiv χ hχ hroot).symm).trans
        (differential_eq_zero χ hχ hroot _).symm }
  hom_inv_id := PeriodicComplex.Hom.ext (LinearMap.ext (sectionsEquiv χ hχ hroot).symm_apply_apply)
  inv_hom_id := PeriodicComplex.Hom.ext (LinearMap.ext (sectionsEquiv χ hχ hroot).apply_symm_apply)

/-- The character of the first diagonal entry. -/
def entryCharacter : EquivGroup Unit 1 1 →* ℂˣ where
  toFun h := borelEntry 0 (h.2.1 0)
  map_one' := map_one _
  map_mul' _ _ := map_mul (borelEntry 0) _ _

/-- The factorization of that character. -/
abbrev entryObj : MixedFactorization (restrictedSpace 1) fun _ => 0 :=
  characterObj entryCharacter (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 0), rfl⟩))))
    fun a _ => isEmptyElim a

/-- The constant is not an invariant section of a non-trivial character. -/
theorem constant_not_invariant :
    (Forms.single ∅ (fun _ => (1 : ℂ)) :
      Finset (Root 1 1) → (closureSpace 1).Point → ℂ) ∉ invariantSections entryObj := by
  intro h
  have e := congrFun (congrFun (h.2 fun _ _ => Units.mk0 2 two_ne_zero) ∅) (unitPoint (origin 1))
  change (monomialWeight Unit ∅ _ : ℂ) • ((entryCharacter _ : ℂ) * _) = _ at e
  simp [monomialWeight_empty, Forms.single_apply_self, entryCharacter, borelEntry, strongIncl] at e

/-- The scaling acts through the representation. -/
theorem scaling_weight (l : ℂˣ) :
    elementForm ((invariantComplex (lambdaObj 1)).rep ((), 1, l, 1)
        (((sectionsEquiv (lambdaCharacter 1) (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)))
          fun _ _ => rfl).symm 1 : invariantSections (lambdaObj 1)))) ∅
      (unitPoint (origin 1)) = (l : ℂ) := by
  have e := congrArg (fun F : functions 1 => (F : FreeTriple 1 → ℂ) (origin 1))
    (sectionsEquiv_rep (lambdaCharacter 1) (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)))
      (fun _ _ => rfl) ((), 1, l, 1)
      ((sectionsEquiv (lambdaCharacter 1) (Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _)))
        fun _ _ => rfl).symm 1))
  refine e.trans ?_
  rw [LinearEquiv.apply_symm_apply]
  exact mul_one (l : ℂ)

/-- For `GL₁` a character gives the structure sheaf twisted by it. -/
theorem character_value :
    Nonempty (invariantComplex (characterObj χ hχ hroot) ≅ twistedSheaf χ hχ) :=
  ⟨characterIso χ hχ hroot⟩

/-! ### The constant -/

theorem constant_fixed (h : EquivGroup Unit n 1) :
    (invariantComplex (trivialObj n)).rep h (oneSection n) = oneSection n :=
  Subtype.ext (funext fun T => funext fun (z : (closureSpace n).Point) => by
    show (monomialWeight Unit T (scalingStrong n h) : ℂ) •
      ((1 : ℂ) * Forms.single ∅ (fun _ => (1 : ℂ)) T _) = Forms.single ∅ (fun _ => (1 : ℂ)) T z
    by_cases hT : T = ∅
    · subst hT
      simp [Forms.single_apply_self, monomialWeight_empty]
    · rw [Forms.single_apply_ne hT]
      exact (congrArg _ (mul_zero (1 : ℂ))).trans (smul_zero _))

theorem constant_even : (invariantComplex (trivialObj n)).sign (oneSection n) = oneSection n :=
  Subtype.ext (funext fun T => funext fun z => by
    show (-1 : ℂ) ^ T.card * Forms.single ∅ (fun _ => (1 : ℂ)) T z =
      Forms.single ∅ (fun _ => (1 : ℂ)) T z
    by_cases hT : T = ∅
    · subst hT
      simp
    · simp [Forms.single_apply_ne hT])

/-- A diagonal entry of `X`. -/
def diagEntry (i : Fin n) : functions n :=
  ⟨fun p => p.pair 0 i i, Algebra.subset_adjoin (Or.inl ⟨(0, i, i), rfl⟩)⟩

theorem diagEntry_smul (i : Fin n) (h : EquivGroup Unit n 1) (p : FreeTriple n) :
    (diagEntry i : FreeTriple n → ℂ) (h • p) =
      ((h.2.2.1 : ℂ) ^ 2)⁻¹ * (diagEntry i : FreeTriple n → ℂ) p := by
  show (FreeTriple.pairFactor h 0 • conj (FreeTriple.matrixPart h) p.pair 0) i i = _
  rw [Matrix.smul_apply, conj_apply_self (FreeTriple.blockTriangular_matrixPart h)
    p.blockTriangular_pair]
  rfl

/-! ### The structure sheaf -/

open FurtherTheory MatrixFactorization.BorelSpace

/-- The polynomials in `Y'`, as a factorization of zero on the triples. -/
def polynomialObj (n : ℕ) : MixedFactorization (freeTripleSpace n) fun _ => 0 :=
  EquivariantFactorization.ofStrict (freeTripleSpace n) _ (W := fibreMaps n ℂ)
    ((regularMapsRep (sliceFibre n)
      (1 : Representation ℂ (EquivGroup Unit n 2) ℂ)).comp (diagonalHom n))
    (isRationalRep_diagonal (isRationalRep_regularMapsRep (sliceFibre n)
      fun w => const_mem_regularMaps w))
    LinearMap.id (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => 0) (fun _ => Submodule.zero_mem _) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ _ => by simp) (fun _ _ => by simp)

theorem polynomialObj_diff : (polynomialObj n).diff = 0 := by
  funext U y
  show Forms.single ∅ (fun _ => (0 : fibreMaps n ℂ →ₗ[ℂ] fibreMaps n ℂ)) U y = 0
  by_cases hU : U = ∅ <;> simp [Forms.single, hU]

theorem isStrict_polynomialObj :
    IsStrict (polynomialObj n).rep (polynomialObj n).rep 1 (polynomialObj n).diff := by
  intro h p w
  rw [polynomialObj_diff]
  exact ((congrArg (_ • ·) (map_zero ((polynomialObj n).rep h))).trans (smul_zero _)).symm

/-- The derived invariants of the structure sheaf of the points `((X, Y, v), Y')` are the regular
maps from the triples `(X, Y, v)` to the polynomials in `Y'`. -/
theorem structureSheaf_value : Nonempty
    ((stableQuasiIsos n).Q.obj (invariantComplex (trivialObj n)) ≅
      (stableQuasiIsos n).Q.obj (sectionsComplex (polynomialObj n) isStrict_polynomialObj)) := by
  obtain ⟨e⟩ := FurtherTheory.nonempty_descent_iso (P := polynomialObj n) (R := trivialObj n)
    (LinearEquiv.refl ℂ (fibreMaps n ℂ))
    (fun T p u A => by rw [polynomialObj_diff, characterObj_diff]; rfl)
    (fun _ _ => rfl)
    (fun h u A => (one_mul (u.1 ((diagonalHom n h)⁻¹ • A))).symm)
  obtain ⟨e'⟩ := FurtherTheory.nonempty_sectionsComplex_iso (P := polynomialObj n)
    (fun T _ => congrFun polynomialObj_diff T) isStrict_polynomialObj
  exact ⟨(stableQuasiIsos n).Q.mapIso e.symm ≪≫ e'.symm⟩

/-! ### A Koszul factorization -/

/-- The character `λ² t`. -/
def koszulCharacter (n : ℕ) : EquivGroup Unit n 1 →* ℂˣ where
  toFun h := h.2.2.1 ^ 2 * h.2.2.2
  map_one' := by simp
  map_mul' g h := by simp [mul_pow, mul_mul_mul_comm]

/-- `(a, b) ↦ (a, λ⁻² t⁻¹ b)`. -/
def koszulRep (n : ℕ) : Representation ℂ (EquivGroup Unit n 1) (ℂ × ℂ) where
  toFun h := LinearMap.id.prodMap ((koszulCharacter n h : ℂ)⁻¹ • LinearMap.id)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [mul_comm]

/-- The Koszul factorization `[xᵢᵢ - xⱼⱼ, 0]`. -/
def koszulObj (i j : Fin n) : MixedFactorization (restrictedSpace n) fun _ => 0 :=
  EquivariantFactorization.ofStrict (restrictedSpace n) _ (W := ℂ × ℂ) (koszulRep n)
    (fun v => by
      have h : (fun h : EquivGroup Unit n 1 => (koszulCharacter n h : ℂ)) ∈
          equivGroupRing unitFunctions n 1 := by
        have h₁ : (fun h : EquivGroup Unit n 1 => (h.2.2.1 : ℂ)) ∈
            equivGroupRing unitFunctions n 1 := Algebra.subset_adjoin (Or.inr (by simp))
        have h₂ : (fun h : EquivGroup Unit n 1 => (h.2.2.2 : ℂ)) ∈
            equivGroupRing unitFunctions n 1 := Algebra.subset_adjoin (Or.inr (by simp))
        convert mul_mem (pow_mem h₁ 2) h₂ using 1
        funext h
        simp [koszulCharacter]
      convert add_mem (smul_vec_mem_regularMaps
          (Subalgebra.one_mem (equivGroupRing unitFunctions n 1)) (v.1, (0 : ℂ)))
        (smul_vec_mem_regularMaps (inv_mem_equivGroupRing h) ((0 : ℂ), v.2)) using 1
      funext h
      ext <;> simp [koszulRep])
    (LinearMap.id.prodMap (-LinearMap.id)) (fun w => by simp)
    (fun h w => by ext <;> simp [koszulRep])
    (fun z => ((diagEntry i - diagEntry j : functions n) : FreeTriple n → ℂ) z.triple •
      (LinearMap.inr ℂ ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ))
    (fun w => smul_vec_mem_regularMaps
      (triple_mem_restrictedRing (diagEntry i - diagEntry j : functions n).2) ((0 : ℂ), w.1))
    (fun _ w => by simp)
    (fun s z w => Prod.ext (by simp [koszulRep]) (by
      show ((diagEntry i : FreeTriple n → ℂ) (strongIncl Unit n 1 s • z.triple) -
        (diagEntry j : FreeTriple n → ℂ) (strongIncl Unit n 1 s • z.triple)) * w.1 =
          (s.2.2.2 : ℂ) * (((koszulCharacter n (strongIncl Unit n 1 s))⁻¹ : ℂ) *
            (((diagEntry i : FreeTriple n → ℂ) z.triple -
              (diagEntry j : FreeTriple n → ℂ) z.triple) * w.1))
      rw [diagEntry_smul, diagEntry_smul]
      have h₁ := (strongIncl Unit n 1 s).2.2.1.ne_zero
      have h₂ := s.2.2.2.ne_zero
      simp only [koszulCharacter, strongIncl, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul,
        Units.val_pow_eq_pow_val] at h₁ ⊢
      field_simp))
    (fun a t z w => Prod.ext (by simp [koszulRep]) (by
      show ((diagEntry i : FreeTriple n → ℂ) (rootSubgroup a t • z.triple) -
        (diagEntry j : FreeTriple n → ℂ) (rootSubgroup a t • z.triple)) * w.1 =
          ((koszulCharacter n (rootSubgroup a t))⁻¹ : ℂ) *
            (((diagEntry i : FreeTriple n → ℂ) z.triple -
              (diagEntry j : FreeTriple n → ℂ) z.triple) * w.1)
      rw [diagEntry_smul, diagEntry_smul]
      simp [koszulCharacter, rootSubgroup])) (fun _ w => by simp)

/-- A constant section of the Koszul factorization. -/
def koszulSection (i j : Fin n) (v : ℂ × ℂ) : invariantSections (koszulObj i j) :=
  ⟨(Forms.single ∅ fun _ => v : Finset (Root n 1) → (closureSpace n).Point → ℂ × ℂ),
    BorelSpace.single_mem_cochains _
      (show (fun _ => v) ∈ regularMaps (closureSpace n).ring (ℂ × ℂ) by
        simpa using smul_vec_mem_regularMaps (Subalgebra.one_mem (closureSpace n).ring) v),
    fun t => funext fun T => funext fun z => by
      show (monomialWeight Unit T ((), t, 1) : ℂ) • koszulRep n (strongIncl Unit n 1 ((), t, 1))
        (Forms.single ∅ (fun _ => v) T _) = Forms.single ∅ (fun _ => v) T z
      by_cases hT : T = ∅
      · subst hT
        ext <;> simp [Forms.single_apply_self, monomialWeight_empty, koszulRep, koszulCharacter,
          strongIncl]
      · simp [Forms.single_apply_ne hT]⟩

/-- In the complex of `[xᵢᵢ - xⱼⱼ, 0]` the differential is multiplication by `xᵢᵢ - xⱼⱼ` from the
even to the odd constants. -/
theorem koszul_differential (i j : Fin n) (v : ℂ × ℂ) :
    (invariantComplex (koszulObj i j)).differential (koszulSection i j v) =
      (diagEntry i - diagEntry j) • koszulSection i j (0, v.1) := by
  let P := koszulObj i j
  let L (y : (closureSpace n).Point) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
    ((diagEntry i - diagEntry j : functions n) : FreeTriple n → ℂ) y.point.triple •
      (LinearMap.inr ℂ ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)
  have e : (forgetElement n).comap P.diff = Forms.single ∅ L := by
    funext U y
    refine (comap_apply (S := restrictedSpace n) _ U y).trans ?_
    by_cases hU : U = ∅
    · subst hU
      rfl
    · exact (congrFun (if_neg hU) y.point).trans
        (congrFun (if_neg hU : Forms.single ∅ L U = 0) y).symm
  have hce : (closureSpace n).ceOn (elementPullback P).rep Finset.univ
      (Forms.single ∅ fun _ => v) = 0 := by
    refine (BorelSpace.ceOn_single_empty _).trans (Finset.sum_eq_zero fun a _ => ?_)
    have h : (closureSpace n).lie (elementPullback P).rep a (fun _ => v) = 0 := by
      refine (congrArg curveDeriv (funext fun t => funext fun z => ?_ :
        (fun t => (closureSpace n).mapRep (elementPullback P).rep (rootSubgroup a t) fun _ => v) =
          fun _ _ => v)).trans (curveDeriv_const _)
      show koszulRep n (restrictHom Unit n (forgetElement n).copies (rootSubgroup a t)) v = v
      ext <;> simp [koszulRep, koszulCharacter, restrictHom, rootSubgroup]
    rw [h]
    funext T z
    simp [Forms.ext_apply, Forms.single]
  have hact : (closureSpace n).act (elementPullback P).sign (elementPullback P).sign
      ((forgetElement n).comap P.diff) (Forms.single ∅ fun _ => v) =
        Forms.signedMap L (Forms.single ∅ fun _ => v) :=
    (congrArg (fun F => (closureSpace n).act (elementPullback P).sign (elementPullback P).sign F
      (Forms.single ∅ fun _ => v)) e).trans
        (BorelSpace.act_single_empty (elementPullback P).sign_sign (L := L)
          (fun z (w : ℂ × ℂ) => show LinearMap.id.prodMap (-LinearMap.id) (L z w) =
            -L z (LinearMap.id.prodMap (-LinearMap.id) w) by simp [L]) _)
  refine Subtype.ext (funext fun T => funext fun (z : (closureSpace n).Point) =>
    (congrArg₂ (· + ·) (congrFun (congrFun hce T) z) (congrFun (congrFun hact T) z)).trans ?_)
  have hm (k : Fin n) : (diagEntry k : FreeTriple n → ℂ) (moved z) =
      (diagEntry k : FreeTriple n → ℂ) z.point.triple := by
    refine (diagEntry_smul k (pointElement z) z.point.triple).trans ?_
    simp [pointElement]
  show (0 : ℂ × ℂ) + (-1 : ℂ) ^ T.card • L z (Forms.single ∅ (fun _ => v) T z) =
    ((diagEntry i : FreeTriple n → ℂ) (moved z) - (diagEntry j : FreeTriple n → ℂ) (moved z)) •
      Forms.single ∅ (fun _ => ((0 : ℂ), v.1)) T z
  rw [hm, hm, zero_add]
  by_cases hT : T = ∅
  · subst hT
    rw [Forms.single_apply_self, Forms.single_apply_self, Finset.card_empty, pow_zero, one_smul]
    rfl
  · simp [Forms.single_apply_ne hT]

end OblomkovRozansky.ClosureInvariantsSanity

end
