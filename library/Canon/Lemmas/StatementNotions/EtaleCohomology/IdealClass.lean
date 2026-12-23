/-
One-cocycles of the sheaf of units over a Dedekind domain and the class group.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Descent
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit

/-!
# One-cocycles of units and ideals

Let `J` be a resolution of the functor of units and `R` a domain with fraction field `F`. A cocycle
`a` in `J¹(R)` that is a coboundary over `F` has an ideal of `R`: on a cover `S`, a section with
differential `a` differs from a section over `F` by a generator of the ideal
(`UnitsResolution.IsClassOn`). Sums go to products, and cocycles with the same ideal differ by a
coboundary.

## Main results

* `EtaleCohomology.map_comap_algebraMap_of_map_le`: descent of ideals.
* `EtaleCohomology.UnitsResolution.exists_map_eq_of_generic`: a section on a cover descends if it
  descends generically and its differential descends.
* `EtaleCohomology.UnitsResolution.exists_eq_nsmul_add_d`: if every ideal class of a Dedekind domain
  `R` is an `N`-th power, every class of `H¹(J(R))` is `N` times a class.
-/

universe u

open TensorProduct Algebra.TensorProduct

namespace StatementNotions.EtaleCohomology

/-- **Descent of ideals.** An ideal of a flat algebra `S` whose two extensions to `S ⊗ S` agree is
extended from the base. -/
theorem map_comap_algebraMap_of_map_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] {c : Ideal S}
    (hc : c.map (includeLeft : S →ₐ[R] S ⊗[R] S) ≤ c.map (includeRight : S →ₐ[R] S ⊗[R] S)) :
    (c.comap (algebraMap R S)).map (algebraMap R S) = c := by
  refine le_antisymm Ideal.map_comap_le fun x hx => ?_
  let a := c.comap (algebraMap R S)
  let i : R ⧸ a →ₐ[R] S ⧸ c := Ideal.quotientMapₐ c (Algebra.ofId R S) le_rfl
  have hi : Function.Injective i := Ideal.quotientMap_injective
  let p : S ⊗[R] S →ₐ[R] S ⊗[R] (S ⧸ c) :=
    Algebra.TensorProduct.map (AlgHom.id R S) (Ideal.Quotient.mkₐ R c)
  have hp : c.map (includeRight : S →ₐ[R] S ⊗[R] S) ≤ RingHom.ker p :=
    Ideal.map_le_iff_le_comap.2 fun y hy => by simp [p, Ideal.Quotient.eq_zero_iff_mem.2 hy]
  have h1 : p (x ⊗ₜ 1) = 0 := hp (hc (Ideal.mem_map_of_mem _ hx))
  have h2 : x ⊗ₜ[R] (1 : R ⧸ a) = 0 :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := S) i.toLinearMap hi
      (by simpa [p] using h1)
  let q : S ⊗[R] (R ⧸ a) →ₐ[R] S ⧸ a.map (algebraMap R S) :=
    productMap (Ideal.Quotient.mkₐ R _) (Ideal.quotientMapₐ _ (Algebra.ofId R S) Ideal.le_comap_map)
  exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [q] using congrArg q h2)

/-- The product of localisations at elements that generate the unit ideal is a cover. -/
lemma faithfullyFlat_pi_away {R : Type u} [CommRing R] {t : Finset R}
    (ht : Ideal.span (t : Set R) = ⊤) :
    Module.FaithfullyFlat R (∀ f : t, Localization.Away (f : R)) := by
  refine Module.FaithfullyFlat.of_comap_surjective fun P => ?_
  obtain ⟨f, hf, hP⟩ : ∃ f ∈ t, f ∉ P.asIdeal := by
    by_contra! h
    exact P.2.ne_top (top_le_iff.1 (ht ▸ Ideal.span_le.2 h))
  obtain ⟨Q, hQ⟩ : P ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
    exact hP
  let π := Pi.evalRingHom (fun f : t => Localization.Away (f : R)) ⟨f, hf⟩
  refine ⟨PrimeSpectrum.comap π Q, ?_⟩
  rw [← hQ, ← PrimeSpectrum.comap_comp_apply]
  rfl

/-- An ideal of a Dedekind domain is principal near a maximal ideal. -/
lemma exists_mul_mem_span {R : Type*} [CommRing R] [IsDedekindDomain R] {I : Ideal R} (hI : I ≠ ⊥)
    (m : Ideal R) [m.IsMaximal] : ∃ f ∉ m, ∃ g ∈ I, ∀ x ∈ I, f * x ∈ Ideal.span {g} := by
  obtain ⟨g, hg, hgm⟩ := SetLike.exists_of_lt
    (lt_of_le_of_ne (Ideal.mul_le_left : I * m ≤ I) fun h =>
      Ideal.IsPrime.ne_top' (mul_left_cancel₀ hI (h.trans (Ideal.mul_top I).symm)))
  obtain ⟨c, hc⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 hg)
  obtain ⟨f, hf, hfm⟩ := SetLike.not_le_iff_exists.1 fun h : c ≤ m =>
    hgm (Ideal.mul_mono_right h (hc ▸ Ideal.mem_span_singleton_self g))
  exact ⟨f, hfm, g, hg, fun x hx => hc ▸ mul_comm f x ▸ Ideal.mul_mem_mul hx hf⟩

/-- Ideals of a Dedekind domain are principal on a cover. -/
lemma exists_cover_map_eq_span {R : Type u} [CommRing R] [IsDedekindDomain R] {I : Ideal R}
    (hI : I ≠ ⊥) : ∃ t : Finset R, Ideal.span (t : Set R) = ⊤ ∧
      ∃ u, I.map (algebraMap R (∀ f : t, Localization.Away (f : R))) = Ideal.span {u} := by
  classical
  have hs : Ideal.span {f : R | ∃ g ∈ I, ∀ x ∈ I, f * x ∈ Ideal.span {g}} = ⊤ := by
    refine by_contra fun h => ?_
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨f, hf, hg⟩ := exists_mul_mem_span hI m
    exact hf (hle (Ideal.subset_span hg))
  obtain ⟨t, hts, ht⟩ := (Ideal.span_eq_top_iff_finite _).1 hs
  choose g hg hgI using hts
  refine ⟨t, ht, fun f => algebraMap R _ (g f.2), le_antisymm ?_ ?_⟩
  · refine Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_span_singleton'.2 ?_
    choose r hr using fun f : t => Ideal.mem_span_singleton'.1 (hgI f.2 x hx)
    refine ⟨fun f => algebraMap R (Localization.Away (f : R)) (r f) *
      IsLocalization.Away.invSelf (f : R), ?_⟩
    ext f
    change algebraMap R (Localization.Away (f : R)) (r f) * IsLocalization.Away.invSelf (f : R) *
      algebraMap R _ (g f.2) = algebraMap R _ x
    rw [mul_right_comm, ← map_mul, hr, map_mul, mul_right_comm, IsLocalization.Away.mul_invSelf,
      one_mul]
  · rw [Ideal.span_singleton_le_iff_mem]
    have h : (fun f : t => algebraMap R (Localization.Away (f : R)) (g f.2)) =
        ∑ f : t, Pi.single f 1 * algebraMap R _ (g f.2) := by
      ext f
      rw [Finset.sum_apply, Finset.sum_eq_single f (fun c _ h => by
        rw [Pi.mul_apply, Pi.single_eq_of_ne' h, zero_mul]) (by simp), Pi.mul_apply,
        Pi.single_eq_same, one_mul]
      rfl
    rw [h]
    exact Ideal.sum_mem _ fun f _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hg f.2))

namespace UnitsResolution

variable {k : Type u} [CommRing k] {J : UnitsResolution k} {R S F : Type u} [CommRing R]
  [CommRing S] [Field F] [Algebra k R] [Algebra k S] [Algebra k F] [Algebra R S] [Algebra R F]
  [IsScalarTower k R S] [IsScalarTower k R F]

/-- A generic formula for a section is inherited by its restrictions. -/
lemma map_includeRight_map {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] (f : S →ₐ[R] T) {s : J.obj 0 S} {b : J.obj 0 F} {v : (F ⊗[R] S)ˣ}
    (h : J.map 0 ((includeRight : S →ₐ[R] F ⊗[R] S).restrictScalars k) s =
      J.map 0 (includeLeft : F →ₐ[k] F ⊗[R] S) b + J.ε _ (.ofMul v)) :
    J.map 0 ((includeRight : T →ₐ[R] F ⊗[R] T).restrictScalars k)
        (J.map 0 (f.restrictScalars k) s) =
      J.map 0 (includeLeft : F →ₐ[k] F ⊗[R] T) b +
        J.ε _ (.ofMul (Units.map (Algebra.TensorProduct.map (AlgHom.id F F) f) v)) := by
  let g := (Algebra.TensorProduct.map (AlgHom.id F F) f).restrictScalars k
  have h1 : ((includeRight : T →ₐ[R] F ⊗[R] T).restrictScalars k).comp (f.restrictScalars k) =
      g.comp ((includeRight : S →ₐ[R] F ⊗[R] S).restrictScalars k) := by
    ext; simp [g]
  have h2 : g.comp (includeLeft : F →ₐ[k] F ⊗[R] S) = includeLeft := by
    ext; simp [g]
  rw [← J.map_comp, h1, J.map_comp, h, map_add, ← J.map_comp, h2, J.map_ε]
  rfl

/-- The difference of the two pull-backs of a section whose differential descends is a unit; a
generic formula for the section determines it. -/
lemma exists_map_sub_map_eq_unit {s : J.obj 0 S} {a : J.obj 1 R}
    (ha : J.d 0 S s = J.map 1 (IsScalarTower.toAlgHom k R S) a) {b : J.obj 0 F}
    {v : (F ⊗[R] S)ˣ} (hb : J.map 0 ((includeRight : S →ₐ[R] F ⊗[R] S).restrictScalars k) s =
      J.map 0 (includeLeft : F →ₐ[k] F ⊗[R] S) b + J.ε _ (.ofMul v)) :
    ∃ w : (S ⊗[R] S)ˣ, J.map 0 (includeLeft : S →ₐ[k] S ⊗[R] S) s -
        J.map 0 ((includeRight : S →ₐ[R] S ⊗[R] S).restrictScalars k) s = J.ε _ (.ofMul w) ∧
      (includeRight (w : S ⊗[R] S) : F ⊗[R] (S ⊗[R] S)) *
          Algebra.TensorProduct.map (AlgHom.id F F) (includeRight : S →ₐ[R] S ⊗[R] S) v =
        Algebra.TensorProduct.map (AlgHom.id F F) (includeLeft : S →ₐ[R] S ⊗[R] S) v := by
  set p : S →ₐ[k] S ⊗[R] S := includeLeft
  set q : S →ₐ[k] S ⊗[R] S := (includeRight : S →ₐ[R] S ⊗[R] S).restrictScalars k
  have hpq : p.comp (IsScalarTower.toAlgHom k R S) = q.comp (IsScalarTower.toAlgHom k R S) := by
    ext r
    simp [p, q, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  obtain ⟨w, hw⟩ := (J.d_eq_zero_iff (J.map 0 p s - J.map 0 q s)).1 (by
    rw [map_sub, J.d_map, J.d_map, ha, ← J.map_comp, ← J.map_comp, hpq, sub_self])
  refine ⟨w.toMul, hw.symm, ?_⟩
  let i : S ⊗[R] S →ₐ[k] F ⊗[R] (S ⊗[R] S) :=
    (includeRight : S ⊗[R] S →ₐ[R] F ⊗[R] (S ⊗[R] S)).restrictScalars k
  have h1 : J.map 0 i (J.map 0 p s) = _ :=
    map_includeRight_map (includeLeft : S →ₐ[R] S ⊗[R] S) hb
  have h2 : J.map 0 i (J.map 0 q s) = _ :=
    map_includeRight_map (includeRight : S →ₐ[R] S ⊗[R] S) hb
  have h3 : J.ε _ (.ofMul (Units.map (i : S ⊗[R] S →* F ⊗[R] (S ⊗[R] S)) w.toMul *
      Units.map (Algebra.TensorProduct.map (AlgHom.id F F) (includeRight : S →ₐ[R] S ⊗[R] S)) v)) =
      J.ε _ (.ofMul (Units.map
        (Algebra.TensorProduct.map (AlgHom.id F F) (includeLeft : S →ₐ[R] S ⊗[R] S)) v)) := by
    rw [ofMul_mul, map_add, ← J.map_ε, ofMul_toMul, hw, map_sub, h1, h2]
    abel
  exact congrArg (fun x => (x.toMul : F ⊗[R] (S ⊗[R] S))) (J.ε_injective _ h3)

section Cover

variable [IsFractionRing R F] [Algebra.Etale R S] [Module.FaithfullyFlat R S]

/-- A section on a cover of a domain descends if it descends generically and its differential
descends. -/
lemma exists_map_eq_of_generic {s : J.obj 0 S} {a : J.obj 1 R}
    (ha : J.d 0 S s = J.map 1 (IsScalarTower.toAlgHom k R S) a) {b : J.obj 0 F}
    (hb : J.map 0 ((includeRight : S →ₐ[R] F ⊗[R] S).restrictScalars k) s =
      J.map 0 (includeLeft : F →ₐ[k] F ⊗[R] S) b) :
    ∃ r, J.map 0 (IsScalarTower.toAlgHom k R S) r = s := by
  obtain ⟨w, hw, h⟩ := exists_map_sub_map_eq_unit ha (b := b) (v := 1) (hb.trans (by simp))
  have hw1 : w = 1 := Units.ext (includeRight_injective (IsFractionRing.injective R F)
    (by simpa only [Units.val_one, map_one, mul_one] using h))
  exact J.exists_map_eq 0 (sub_eq_zero.1 (by rw [hw, hw1, ofMul_one, map_zero]))

variable (J F) in
/-- On the cover `S` of a domain `R` with fraction field `F`, the class of a one-cocycle `a` is that
of the ideal `I`: a section `s` with differential `a` differs from a section over `F` by a generator
of the ideal. -/
def IsClassOn (S : Type u) [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (a : J.obj 1 R) (I : Ideal R) : Prop :=
  ∃ (s : J.obj 0 S) (b : J.obj 0 F) (u : S) (v : (F ⊗[R] S)ˣ),
    J.d 0 S s = J.map 1 (IsScalarTower.toAlgHom k R S) a ∧
    I.map (algebraMap R S) = Ideal.span {u} ∧ 1 ⊗ₜ u = (v : F ⊗[R] S) ∧
    J.map 0 ((includeRight : S →ₐ[R] F ⊗[R] S).restrictScalars k) s =
      J.map 0 (includeLeft : F →ₐ[k] F ⊗[R] S) b + J.ε _ (.ofMul v)

omit [IsFractionRing R F] [Algebra.Etale R S] [Module.FaithfullyFlat R S] in
/-- The ideal of a cocycle stays the same on a finer cover. -/
lemma IsClassOn.of_algHom {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] (f : S →ₐ[R] T) {a : J.obj 1 R} {I : Ideal R}
    (h : J.IsClassOn F S a I) : J.IsClassOn F T a I := by
  obtain ⟨s, b, u, v, hs, hu, hv, hb⟩ := h
  refine ⟨_, b, f u, _, ?_, ?_, ?_, map_includeRight_map f hb⟩
  · rw [J.d_map, hs, ← J.map_comp]
    congr 2
    ext
    simp
  · rw [← f.comp_algebraMap, ← Ideal.map_map, hu, Ideal.map_span, Set.image_singleton]
    rfl
  · simp [← hv]

omit [IsFractionRing R F] [Algebra.Etale R S] [Module.FaithfullyFlat R S] in
/-- The ideal of a sum is the product. -/
lemma IsClassOn.add {a a' : J.obj 1 R} {I I' : Ideal R} (h : J.IsClassOn F S a I)
    (h' : J.IsClassOn F S a' I') : J.IsClassOn F S (a + a') (I * I') := by
  obtain ⟨s, b, u, v, hs, hu, hv, hb⟩ := h
  obtain ⟨s', b', u', v', hs', hu', hv', hb'⟩ := h'
  refine ⟨s + s', b + b', u * u', v * v', by rw [map_add, hs, hs', map_add], ?_, ?_, ?_⟩
  · rw [Ideal.map_mul, hu, hu', Ideal.span_singleton_mul_span_singleton]
  · rw [Units.val_mul, ← hv, ← hv', tmul_mul_tmul, one_mul]
  · rw [map_add, hb, hb', map_add, ofMul_mul, map_add]
    abel

omit [Algebra.Etale R S] [Module.FaithfullyFlat R S] in
variable (J F S) in
/-- Principal ideals belong to coboundaries. -/
lemma isClassOn_zero_span {c : R} (hc : c ≠ 0) : J.IsClassOn F S 0 (Ideal.span {c}) := by
  let w : Fˣ := Units.mk0 (algebraMap R F c)
    ((map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hc)
  refine ⟨0, -J.ε F (.ofMul w), algebraMap R S c,
    Units.map (includeLeft : F →ₐ[k] F ⊗[R] S) w, by rw [map_zero, map_zero], ?_, ?_, ?_⟩
  · rw [Ideal.map_span, Set.image_singleton]
  · simp [w, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  · rw [map_zero, map_neg, J.map_ε, neg_add_cancel]

/-- Cocycles with the same ideal differ by a coboundary. -/
lemma IsClassOn.exists_d_eq_sub {a a' : J.obj 1 R} {I : Ideal R} (h : J.IsClassOn F S a I)
    (h' : J.IsClassOn F S a' I) : ∃ r, J.d 0 R r = a - a' := by
  obtain ⟨s, b, u, v, hs, hu, hv, hb⟩ := h
  obtain ⟨s', b', u', v', hs', hu', hv', hb'⟩ := h'
  let i : S →ₐ[k] F ⊗[R] S := (includeRight : S →ₐ[R] F ⊗[R] S).restrictScalars k
  have hi : Function.Injective i := includeRight_injective (IsFractionRing.injective R F)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 (hu' ▸ hu ▸ Ideal.mem_span_singleton_self u)
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (hu ▸ hu' ▸ Ideal.mem_span_singleton_self u')
  have hxy : x * y = 1 := hi ((Units.mul_left_inj v').1 (by
    change i (x * y) * v' = i 1 * v'
    rw [← hv']
    change i (x * y) * i u' = i 1 * i u'
    rw [← map_mul, ← map_mul, mul_right_comm, hx, one_mul, mul_comm, hy]))
  let w : Sˣ := Units.mkOfMulEqOne x y hxy
  have hw : v = Units.map (i : S →* F ⊗[R] S) w * v' := Units.ext (by
    rw [Units.val_mul, ← hv, ← hv']
    exact (congrArg i hx.symm).trans (map_mul i x u'))
  have hd : J.d 0 S (s - s' - J.ε S (.ofMul w)) =
      J.map 1 (IsScalarTower.toAlgHom k R S) (a - a') := by
    rw [map_sub, map_sub, hs, hs', (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, sub_zero, map_sub]
  obtain ⟨r, hr⟩ := exists_map_eq_of_generic (F := F) hd (b := b - b') (by
    rw [map_sub, map_sub, hb, hb', J.map_ε, hw, ofMul_mul, map_add, map_sub]
    abel)
  exact ⟨r, J.map_algebraMap_injective 1 (S := S) (by rw [← J.d_map, hr, hd])⟩

end Cover

variable (J) in
/-- A one-cocycle that is a coboundary generically has the class of an ideal on some cover. -/
lemma exists_isClassOn [IsDomain R] [IsFractionRing R F] {a : J.obj 1 R} (ha : J.d 1 R a = 0)
    {b : J.obj 0 F} (hb : J.d 0 F b = J.map 1 (IsScalarTower.toAlgHom k R F) a) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (_ : Algebra R S) (_ : IsScalarTower k R S)
      (_ : Algebra.Etale R S) (_ : Module.FaithfullyFlat R S) (I : Ideal R), I ≠ ⊥ ∧
      J.IsClassOn F S a I := by
  obtain ⟨S, _, _, _, _, _, _, s, hs⟩ := J.exists_cover a ha
  let i : S →ₐ[k] F ⊗[R] S := (includeRight : S →ₐ[R] F ⊗[R] S).restrictScalars k
  let j : F →ₐ[k] F ⊗[R] S := includeLeft
  obtain ⟨w, hw⟩ := (J.d_eq_zero_iff (J.map 0 i s - J.map 0 j b)).1 (by
    have h : i.comp (IsScalarTower.toAlgHom k R S) = j.comp (IsScalarTower.toAlgHom k R F) := by
      ext r
      simp [i, j, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [map_sub, J.d_map, J.d_map, hs, hb, ← J.map_comp, ← J.map_comp, h, sub_self])
  obtain ⟨⟨u, c⟩, hu⟩ := IsLocalizedModule.surj (nonZeroDivisors R) (TensorProduct.mk R F S 1)
    (w.toMul : F ⊗[R] S)
  let γ : Fˣ := Units.mk0 (algebraMap R F c) ((map_ne_zero_iff _ (IsFractionRing.injective R F)).2
    (nonZeroDivisors.ne_zero c.2))
  let v : (F ⊗[R] S)ˣ := Units.map (j : F →* F ⊗[R] S) γ * w.toMul
  have hv : 1 ⊗ₜ u = (v : F ⊗[R] S) := by
    refine hu.symm.trans ?_
    rw [Submonoid.smul_def, Algebra.smul_def, Units.val_mul]
    rfl
  have hb' : J.map 0 i s = J.map 0 j (b - J.ε F (.ofMul γ)) + J.ε _ (.ofMul v) := by
    rw [map_sub, J.map_ε, ofMul_mul, map_add, ofMul_toMul, hw]
    abel
  obtain ⟨e, -, he⟩ := exists_map_sub_map_eq_unit hs hb'
  have he' : (e : S ⊗[R] S) * (includeRight : S →ₐ[R] S ⊗[R] S) u =
      (includeLeft : S →ₐ[R] S ⊗[R] S) u :=
    includeRight_injective (A := F) (IsFractionRing.injective R F) (by simpa [← hv] using he)
  have hc : (Ideal.span {u}).map (includeLeft : S →ₐ[R] S ⊗[R] S) ≤
      (Ideal.span {u}).map (includeRight : S →ₐ[R] S ⊗[R] S) := by
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton'.2 ⟨e, he'⟩
  have hI := map_comap_algebraMap_of_map_le hc
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, _, fun h => ?_, s, _, u, v, hs, hI, hv, hb'⟩
  rw [h, Ideal.map_bot, eq_comm, Ideal.span_singleton_eq_bot] at hI
  have : Nontrivial (F ⊗[R] S) := inferInstance
  exact v.ne_zero (by rw [← hv, hI, tmul_zero])

variable (J F) in
/-- An ideal that becomes principal on a cover has a one-cocycle. -/
lemma exists_isClassOn_of_map_eq_span [IsDomain R] [IsFractionRing R F] [Algebra.Etale R S]
    [Module.FaithfullyFlat R S] {I : Ideal R} (hI : I ≠ ⊥) {u : S}
    (hu : I.map (algebraMap R S) = Ideal.span {u}) :
    ∃ a, J.d 1 R a = 0 ∧ J.IsClassOn F S a I := by
  obtain ⟨c, hcI, hc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 (hu ▸ Ideal.mem_map_of_mem (algebraMap R S) hcI)
  have hreg {T : Type u} [CommRing T] [Algebra R T] [Module.Flat R T] (f : S →ₐ[R] T) :
      f u ∈ nonZeroDivisors T := by
    refine (mul_mem_nonZeroDivisors.1 (?_ : f x * f u ∈ _)).2
    rw [← map_mul, hx, AlgHom.commutes]
    have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := T)
      (mem_nonZeroDivisors_of_ne_zero hc)
    exact mem_nonZeroDivisors_iff_right.2 fun y hy =>
      h (by simpa [Algebra.smul_def, mul_comm] using hy)
  -- the two generators on the intersection differ by a unit
  let p : S →ₐ[R] S ⊗[R] S := includeLeft
  let q : S →ₐ[R] S ⊗[R] S := includeRight
  have hspan (f : S →ₐ[R] S ⊗[R] S) : Ideal.span {f u} = I.map (algebraMap R (S ⊗[R] S)) := by
    rw [← f.comp_algebraMap, ← Ideal.map_map, hu, Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1
    ((hspan p).trans (hspan q).symm ▸ Ideal.mem_span_singleton_self (p u))
  obtain ⟨e', he'⟩ := Ideal.mem_span_singleton'.1
    ((hspan q).trans (hspan p).symm ▸ Ideal.mem_span_singleton_self (q u))
  have hee : e * e' = 1 := by
    refine sub_eq_zero.1 (mem_nonZeroDivisors_iff_right.1 (hreg p) _ ?_)
    rw [sub_mul, mul_assoc, he', he, one_mul, sub_self]
  let w : (S ⊗[R] S)ˣ := Units.mkOfMulEqOne e e' hee
  -- it is the coboundary of a section, whose differential descends
  obtain ⟨y, hy⟩ := J.exists_map_sub_map_eq 0 (R := R) (S := S) (x := J.ε _ (.ofMul w)) (by
    rw [J.map_ε, J.map_ε, J.map_ε, ← map_add, ← ofMul_mul]
    congr 2
    let r₁ := Algebra.TensorProduct.map p (AlgHom.id R S)
    let r₂ : S ⊗[R] S →ₐ[R] (S ⊗[R] S) ⊗[R] S := includeLeft
    let r₃ := Algebra.TensorProduct.map q (AlgHom.id R S)
    have h₁ : r₃ (q u) = r₁ (q u) := by simp [r₁, r₃, p, q]
    have h₂ : r₂ (p u) = r₁ (p u) := by simp [r₁, r₂, p]
    have h₃ : r₃ (p u) = r₂ (q u) := by simp [r₂, r₃, p, q]
    have h : r₁ e = r₂ e * r₃ e := by
      refine sub_eq_zero.1 (mem_nonZeroDivisors_iff_right.1 (hreg (r₃.comp q)) _ ?_)
      change (r₁ e - r₂ e * r₃ e) * r₃ (q u) = 0
      rw [sub_mul, mul_assoc, ← map_mul, he, h₁, ← map_mul, he, h₃, ← map_mul, he, h₂, sub_self]
    exact Units.ext h)
  obtain ⟨a, ha⟩ := J.exists_map_eq 1 (R := R) (x := J.d 0 S y) (by
    rw [← sub_eq_zero, ← J.d_map, ← J.d_map, ← map_sub, hy]
    exact (J.d_eq_zero_iff _).2 ⟨_, rfl⟩)
  refine ⟨a, J.map_algebraMap_injective 2 (S := S) (by rw [← J.d_map, ha, J.d_d, map_zero]), ?_⟩
  -- the section is the generator up to a section over the fraction field
  let i : S →ₐ[R] F ⊗[R] S := includeRight
  have hc' : algebraMap R F c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hc
  let v : (F ⊗[R] S)ˣ := Units.mkOfMulEqOne (i u) ((algebraMap R F c)⁻¹ ⊗ₜ x) (by
    rw [show i u = 1 ⊗ₜ u from rfl, tmul_mul_tmul, one_mul, mul_comm u, hx,
      Algebra.algebraMap_eq_smul_one (A := S), ← TensorProduct.smul_tmul, Algebra.smul_def,
      mul_inv_cancel₀ hc', one_def])
  let P : F ⊗[R] S →ₐ[F] (F ⊗[R] S) ⊗[F] (F ⊗[R] S) := includeLeft
  let Q : F ⊗[R] S →ₐ[F] (F ⊗[R] S) ⊗[F] (F ⊗[R] S) := includeRight
  let m : S ⊗[R] S →ₐ[R] (F ⊗[R] S) ⊗[F] (F ⊗[R] S) :=
    productMap ((P.restrictScalars R).comp i) ((Q.restrictScalars R).comp i)
  obtain ⟨b, hb⟩ := J.exists_map_eq 0 (R := F)
    (x := J.map 0 (i.restrictScalars k) y - J.ε _ (.ofMul v)) (by
      have hP : (P.restrictScalars k).comp (i.restrictScalars k) =
          (m.restrictScalars k).comp (p.restrictScalars k) := by
        ext; simp [m, p]
      have hQ : (Q.restrictScalars k).comp (i.restrictScalars k) =
          (m.restrictScalars k).comp (q.restrictScalars k) := by
        ext; simp [m, q]
      have hw : m e * Q (i u) = P (i u) := by
        rw [show Q (i u) = m (q u) from AlgHom.congr_fun hQ u, ← map_mul, he]
        exact (AlgHom.congr_fun hP u).symm
      change J.map 0 (P.restrictScalars k) _ = J.map 0 (Q.restrictScalars k) _
      rw [map_sub, map_sub, J.map_ε, J.map_ε, ← J.map_comp, ← J.map_comp, hP, hQ, J.map_comp,
        J.map_comp, sub_eq_sub_iff_sub_eq_sub, ← map_sub]
      refine (congrArg _ hy).trans ?_
      rw [J.map_ε, ← map_sub, ← ofMul_div]
      exact congrArg (fun x => J.ε _ (.ofMul x)) (eq_div_iff_mul_eq'.2 (Units.ext hw)))
  exact ⟨y, b, u, v, ha.symm, hu, rfl, (eq_sub_iff_add_eq.1 hb).symm⟩

/-- The ideal of a multiple is a power. -/
lemma IsClassOn.nsmul [IsDomain R] [IsFractionRing R F] {a : J.obj 1 R}
    {I : Ideal R} (h : J.IsClassOn F S a I) (N : ℕ) : J.IsClassOn F S (N • a) (I ^ N) := by
  induction N with
  | zero =>
    rw [zero_smul, pow_zero, Ideal.one_eq_top, ← Ideal.span_singleton_one]
    exact isClassOn_zero_span J S F one_ne_zero
  | succ N ih => exact succ_nsmul a N ▸ pow_succ I N ▸ ih.add h

variable (J F) in
/-- **Divisibility of the first cohomology of units**: if every ideal class of a Dedekind domain is
an `N`-th power, every one-cocycle is `N` times a cocycle up to a coboundary. -/
theorem exists_eq_nsmul_add_d [IsDedekindDomain R] [IsFractionRing R F]
    (hF : ∀ a : J.obj 1 F, J.d 1 F a = 0 → ∃ b, J.d 0 F b = a) {N : ℕ}
    (hN : ∀ c : ClassGroup R, ∃ e, e ^ N = c) {a : J.obj 1 R} (ha : J.d 1 R a = 0) :
    ∃ a', J.d 1 R a' = 0 ∧ ∃ r, a = N • a' + J.d 0 R r := by
  obtain ⟨b, hb⟩ := hF (J.map 1 (IsScalarTower.toAlgHom k R F) a) (by
    rw [J.d_map, ha, map_zero])
  obtain ⟨S, _, _, _, _, _, _, I, hI, h⟩ := J.exists_isClassOn ha hb
  obtain ⟨e, he⟩ := hN (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩)
  obtain ⟨⟨I', hI'⟩, rfl⟩ := ClassGroup.mk0_surjective e
  rw [← map_pow, eq_comm, ClassGroup.mk0_eq_mk0_iff] at he
  obtain ⟨x, y, hx, hy, hxy⟩ := he
  obtain ⟨t, ht, u, hu⟩ := exists_cover_map_eq_span (nonZeroDivisors.ne_zero hI')
  have := faithfullyFlat_pi_away ht
  obtain ⟨a', ha', h'⟩ := exists_isClassOn_of_map_eq_span J F (nonZeroDivisors.ne_zero hI') hu
  let S' := ∀ f : t, Localization.Away (f : R)
  have : Algebra.Etale R (S ⊗[R] S') := Algebra.Etale.comp R S _
  have : Module.FaithfullyFlat R (S ⊗[R] S') := Module.FaithfullyFlat.trans R S _
  have h1 := (isClassOn_zero_span J (S ⊗[R] S') F hx).add
    (h.of_algHom (includeLeft : S →ₐ[R] S ⊗[R] S'))
  have h2 := (isClassOn_zero_span J (S ⊗[R] S') F hy).add
    ((h'.of_algHom (includeRight : S' →ₐ[R] S ⊗[R] S')).nsmul N)
  obtain ⟨r, hr⟩ := h1.exists_d_eq_sub (hxy ▸ h2)
  exact ⟨a', ha', r, by rw [hr]; abel⟩

end UnitsResolution

end StatementNotions.EtaleCohomology
