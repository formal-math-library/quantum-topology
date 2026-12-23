import Canon.NumberTheory.ArithmeticDuality.PerfectUnipotent
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Field.ZMod
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Exponent

universe w u

open CategoryTheory Limits MonObj ZeroObject

namespace AlgebraicGeometry.PerfectUnipotentSanity

/-- A group `H` as a group object of `Type u`. -/
noncomputable abbrev typeGrp (H : Type u) [Group H] : Grp (Type u) :=
  GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of H)

/-- In `Type`, the power `(𝟙 H)^m` of the group `Hom(H, H)` is `g ↦ g^m`. -/
theorem typeGrp_pow_apply (H : Type u) [Group H] (m : ℕ) (g : H) :
    ((𝟙 (typeGrp H).X ^ m : (typeGrp H).X ⟶ (typeGrp H).X) g : H) = g ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ m ih => rw [pow_succ, pow_succ, ← ih]; rfl

/-- If `(𝟙 G)^n = 1` then every `z : X ⟶ G` has `z^n = 1`. -/
theorem pow_eq_one_of_id_pow {C : Type*} [Category C] [CartesianMonoidalCategory C] {X G : C}
    [GrpObj G] {n : ℕ} (h : 𝟙 G ^ n = 1) (z : X ⟶ G) : z ^ n = 1 := by
  rw [← Category.comp_id z, ← MonObj.comp_pow, h, MonObj.comp_one]

/-- Conjugating `a ↦ aⁿ` by a ring isomorphism. -/
theorem bijective_pow_congr {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (n : ℕ) :
    Function.Bijective (fun a : A => a ^ n) ↔ Function.Bijective (fun b : B => b ^ n) := by
  have : (fun b : B => b ^ n) = e ∘ (fun a : A => a ^ n) ∘ e.symm := by
    funext b; simp only [Function.comp_apply, map_pow, RingEquiv.apply_symm_apply]
  rw [this, EquivLike.comp_bijective, EquivLike.bijective_comp]

variable (p : ℕ) [hp : Fact p.Prime]

/-- A scheme of characteristic `p` with `s ↦ sᵖ` bijective on all sections is perfect. -/
theorem isPerfect_of_bijective_pow {X : Scheme.{u}} (h : (p : Γ(X, ⊤)) = 0)
    (H : ∀ U : X.Opens, Function.Bijective fun s : Γ(X, U) => s ^ p) : X.IsPerfect p := by
  refine ⟨h, ?_⟩
  let f := X.absoluteFrobenius p h
  have : IsIso f.toPshHom.base := by change IsIso (𝟙 _); infer_instance
  have : ∀ U, IsIso (f.toPshHom.c.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).2 (H U.unop)
  have : IsIso f.toPshHom.c := NatIso.isIso_of_isIso_app _
  have : IsIso f.toPshHom := PresheafedSpace.isIso_of_components _
  exact @isIso_of_reflects_iso _ _ _ _ _ _ f (Scheme.forgetToLocallyRingedSpace ⋙
    LocallyRingedSpace.forgetToSheafedSpace ⋙ SheafedSpace.forgetToPresheafedSpace) this _

/-- `Spec 𝔽_p` is a perfect scheme. -/
theorem isPerfect_spec_zmod : (Spec (.of (ZMod p))).IsPerfect p := by
  have e := (Scheme.ΓSpecIso (.of (ZMod p))).commRingCatIsoToRingEquiv
  refine isPerfect_of_bijective_pow p
    (by
      have h0 := congrArg e.symm (CharP.cast_eq_zero (ZMod p) p)
      simp only [map_natCast, map_zero] at h0
      exact h0) fun U => ?_
  by_cases hU : U = ⊥
  · subst hU
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩
  · have hT : U = ⊤ := by
      obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).1 hU
      refine eq_top_iff.2 fun y _ => ?_
      have hxy : x = y := Subsingleton.elim (α := PrimeSpectrum (ZMod p)) x y
      exact hxy ▸ hx
    subst hT
    exact (bijective_pow_congr e.symm p).1 (PerfectRing.bijective_frobenius (R := ZMod p) (p := p))

/-- The identity of a perfect scheme exhibits it as its own perfection. -/
theorem isPerfection_id {X : Scheme.{u}} (hX : X.IsPerfect p) : Scheme.IsPerfection p (𝟙 X) :=
  ⟨hX, fun Y _ => ⟨fun a b h => by simpa only [Category.comp_id] using h,
    fun b => ⟨b, by simp only [Category.comp_id]⟩⟩⟩

/-- `Spec k` is a perfect scheme for a perfect field `k` of characteristic `p`. -/
theorem isPerfect_spec_field (k : Type u) [Field k] [CharP k p] [PerfectRing k p] :
    (Spec (.of k)).IsPerfect p := by
  have e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  refine isPerfect_of_bijective_pow p
    (by
      have h0 := congrArg e.symm (CharP.cast_eq_zero k p)
      simp only [map_natCast, map_zero] at h0
      exact h0) fun U => ?_
  by_cases hU : U = ⊥
  · subst hU
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩
  · have hT : U = ⊤ := by
      obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).1 hU
      refine eq_top_iff.2 fun y _ => ?_
      have hxy : x = y := Subsingleton.elim (α := PrimeSpectrum k) x y
      exact hxy ▸ hx
    subst hT
    exact (bijective_pow_congr e.symm p).1 (PerfectRing.bijective_frobenius (R := k) (p := p))

/-- Two functors into groups whose values are all trivial groups are isomorphic. -/
theorem nonempty_iso_of_subsingleton {D : Type*} [Category D] (F G : D ⥤ GrpCat.{u})
    (hF : ∀ U, Subsingleton (F.obj U)) (hG : ∀ U, Subsingleton (G.obj U)) : Nonempty (F ≅ G) :=
  ⟨NatIso.ofComponents
    (fun U => letI := hF U; letI := hG U
      letI : Unique (F.obj U) := uniqueOfSubsingleton 1
      letI : Unique (G.obj U) := uniqueOfSubsingleton 1
      MulEquiv.ofUnique.toGrpIso)
    (fun _ => by ext; exact (hG _).elim _ _)⟩

/-- Agreement: a group `H`, as a group object of `Type`, is `p`-primary iff Mathlib's exponent
of `H` divides a power of `p`. -/
theorem isPPrimary_typeGrp_iff (H : Type u) [Group H] :
    GrpObj.IsPPrimary p (typeGrp H).X ↔ ∃ n : ℕ, Monoid.exponent H ∣ p ^ n := by
  simp_rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  refine exists_congr fun n => ⟨fun h g => ?_, fun h => ?_⟩
  · rw [← typeGrp_pow_apply, h]; rfl
  · exact ConcreteCategory.hom_ext _ _ fun g => (typeGrp_pow_apply H _ g).trans (h g)

/-- `ℤ/4` is `2`-primary. -/
theorem isPPrimary_zmod_four : GrpObj.IsPPrimary 2 (typeGrp (Multiplicative (ZMod 4))).X := by
  rw [isPPrimary_typeGrp_iff]
  refine ⟨2, Monoid.exponent_dvd_iff_forall_pow_eq_one.2 fun g => ?_⟩
  rw [← ofAdd_toAdd g, ← ofAdd_nsmul, nsmul_eq_mul]
  have h4 : ((2 ^ 2 : ℕ) : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, ofAdd_zero]

/-- Non-instance: `ℤ/3` is not `2`-primary, although it is killed by `3`. -/
theorem not_isPPrimary_zmod_three :
    ¬ GrpObj.IsPPrimary 2 (typeGrp (Multiplicative (ZMod 3))).X := by
  rw [isPPrimary_typeGrp_iff]
  rintro ⟨n, h⟩
  have h1 := (Monoid.exponent_dvd_iff_forall_pow_eq_one.1 h) (Multiplicative.ofAdd 1)
  rw [← ofAdd_nsmul, ofAdd_eq_one, nsmul_eq_mul, _root_.mul_one, ZMod.natCast_eq_zero_iff] at h1
  have h2 := Nat.prime_three.dvd_of_dvd_pow h1
  norm_num at h2

/-- The trivial group scheme over `Spec 𝔽_p` is an object of `G(p^n)`. -/
theorem nonempty_perfectTorsion_spec_zmod (n : ℕ) :
    Nonempty (GroupScheme.PerfectTorsion p (Spec (.of (ZMod p))) n) :=
  ⟨⟨CommGrp.trivial _, by change IsAffineHom (𝟙 _); infer_instance,
    ⟨(CommGrp.trivial (Over (Spec (.of (ZMod p))))).X, 𝟙 _,
      by change LocallyOfFiniteType (𝟙 _); infer_instance,
      by change QuasiCompact (𝟙 _); infer_instance, isPerfection_id p (isPerfect_spec_zmod p)⟩,
    CartesianMonoidalCategory.toUnit_unique _ _⟩⟩

/-- The trivial group scheme over `Spec 𝔽_p` is an object of `G(p^∞)`. -/
theorem nonempty_perfectPPrimary_spec_zmod :
    Nonempty (GroupScheme.PerfectPPrimary p (Spec (.of (ZMod p)))) :=
  ⟨⟨CommGrp.trivial _, by change IsAffineHom (𝟙 _); infer_instance,
    ⟨(CommGrp.trivial (Over (Spec (.of (ZMod p))))).X, 𝟙 _,
      by change LocallyOfFiniteType (𝟙 _); infer_instance,
      by change QuasiCompact (𝟙 _); infer_instance, isPerfection_id p (isPerfect_spec_zmod p)⟩,
    0, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩

/-- Degenerate case: an object of `G(p^0)` is the trivial group, `𝟙 G = 1`. -/
theorem perfectTorsion_zero_trivial (S : Scheme.{u}) (G : GroupScheme.PerfectTorsion p S 0) :
    𝟙 G.obj.X = 1 := by
  simpa only [pow_zero, pow_one] using G.property.2.2

/-- Characterisation: `G(p^∞) = ⋃ₙ G(p^n)`. -/
theorem perfectPPrimary_iff_exists_perfectTorsion (S : Scheme.{u}) (G : CommGrp (Over S)) :
    (∃ G' : GroupScheme.PerfectPPrimary p S, G'.obj = G) ↔
      ∃ (n : ℕ) (G' : GroupScheme.PerfectTorsion p S n), G'.obj = G := by
  constructor
  · rintro ⟨⟨G, ha, hY, n, hn⟩, rfl⟩
    exact ⟨n, ⟨G, ha, hY, hn⟩, rfl⟩
  · rintro ⟨n, ⟨G, ha, hY, hn⟩, rfl⟩
    exact ⟨⟨G, ha, hY, n, hn⟩, rfl⟩

/-- Characterisation: an object of `G(p^∞)` is a perfect scheme, affine over `S`. -/
theorem perfectPPrimary_isPerfect (S : Scheme.{u}) (G : GroupScheme.PerfectPPrimary p S) :
    G.obj.X.left.IsPerfect p ∧ IsAffineHom G.obj.X.hom := by
  obtain ⟨ha, ⟨_, _, -, -, hε⟩, -⟩ := G.property
  exact ⟨hε.1, ha⟩

/-- Degenerate case: if `p ≠ 0` in `k`, `G(p^∞)` over `Spec k` is empty. A perfect `G` has
`p = 0` in `Γ(G, O_G)`, and the unit section `Spec k ⟶ G` carries this to `p = 0` in `k`. -/
theorem isEmpty_perfectPPrimary_of_natCast_ne_zero (k : Type u) [Field k] (hk : (p : k) ≠ 0) :
    IsEmpty (GroupScheme.PerfectPPrimary p (Spec (.of k))) := by
  refine ⟨fun G => hk ?_⟩
  obtain ⟨-, ⟨_, _, -, -, hε⟩, -⟩ := G.property
  obtain ⟨h0, -⟩ := hε.1
  let s : Over.mk (𝟙 (Spec (.of k))) ⟶ G.obj.X :=
    CartesianMonoidalCategory.toUnit _ ≫ η[G.obj.X]
  have h1 := congrArg (s.left.appTop).hom h0
  rw [map_natCast, map_zero] at h1
  have h2 := congrArg (Scheme.ΓSpecIso (.of k)).hom.hom h1
  rwa [map_natCast, map_zero] at h2

variable (k : Type u) [Field k] [HasSheafify (PerfectSite.topology p k) AddCommGrpCat.{u}]
  [HasDerivedCategory.{w} (Sheaf (PerfectSite.topology p k) AddCommGrpCat.{u})]

/-- Characterisation: the cohomology of an object of `D^b(G(p^∞))` vanishes in large degrees. -/
theorem boundedPPrimaryDerived_bddAbove (K : PerfectSite.BoundedPPrimaryDerived.{w} p k) :
    ∃ b : ℤ, ∀ i, b < i → IsZero ((DerivedCategory.homologyFunctor _ i).obj K.obj) := by
  obtain ⟨_, b, h⟩ := K.property.1
  exact ⟨b, fun i hi => h i (Or.inr hi)⟩

/-- Characterisation: each cohomology presheaf of groups of an object of `D^b(G(p^∞))` is killed
by a power of `p`. -/
theorem boundedPPrimaryDerived_homology_torsion (K : PerfectSite.BoundedPPrimaryDerived.{w} p k)
    (i : ℤ) : ∃ m : ℕ, ∀ U (y : (((DerivedCategory.homologyFunctor _ i).obj K.obj).obj ⋙
      AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat).obj U), y ^ (p ^ m) = 1 := by
  obtain ⟨G, ⟨e⟩⟩ := K.property.2 i
  obtain ⟨m, hm⟩ := G.property.2.2
  refine ⟨m, fun U y => (e.app U).groupIsoToMulEquiv.injective ?_⟩
  rw [map_pow, map_one]
  exact pow_eq_one_of_id_pow hm _

/-- Degenerate case: if `p ≠ 0` in `k`, `D^b(G(p^∞))` is empty (no cohomology sheaf can be
represented by an object of `G(p^∞)`). -/
theorem isEmpty_boundedPPrimaryDerived_of_natCast_ne_zero (hk : (p : k) ≠ 0) :
    IsEmpty (PerfectSite.BoundedPPrimaryDerived.{w} p k) :=
  ⟨fun K => (isEmpty_perfectPPrimary_of_natCast_ne_zero p k hk).false (K.property.2 0).choose⟩

/-- Over a perfect field `k` of characteristic `p`, the zero complex is an object of
`D^b(G(p^∞))`; each of its cohomology sheaves is represented by the trivial group scheme
`Spec k`. -/
theorem exists_isZero_boundedPPrimaryDerived [CharP k p] [PerfectRing k p] :
    ∃ K : PerfectSite.BoundedPPrimaryDerived.{w} p k, IsZero K.obj := by
  have hZ : ∀ i, IsZero ((DerivedCategory.homologyFunctor _ i).obj
      (0 : DerivedCategory (Sheaf (PerfectSite.topology p k) AddCommGrpCat.{u}))) :=
    fun i => (DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _)
  let G₀ : GroupScheme.PerfectPPrimary p (Spec (.of k)) :=
    ⟨CommGrp.trivial _, by change IsAffineHom (𝟙 _); infer_instance,
      ⟨(CommGrp.trivial (Over (Spec (.of k)))).X, 𝟙 _,
        by change LocallyOfFiniteType (𝟙 _); infer_instance,
        by change QuasiCompact (𝟙 _); infer_instance,
        isPerfection_id p (isPerfect_spec_field p k)⟩,
      0, CartesianMonoidalCategory.toUnit_unique _ _⟩
  refine ⟨⟨0, ⟨0, 0, fun i _ => hZ i⟩, fun i => ⟨G₀, ⟨?_⟩⟩⟩, isZero_zero _⟩
  have hL : ∀ U, Subsingleton ((((DerivedCategory.homologyFunctor _ i).obj
      (0 : DerivedCategory (Sheaf (PerfectSite.topology p k) AddCommGrpCat.{u}))).obj ⋙
      AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat GrpCat).obj U) := fun U =>
    AddCommGrpCat.subsingleton_of_isZero
      ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj U).map_isZero (hZ i))
  have hR : ∀ U, Subsingleton (((ObjectProperty.ι (Scheme.IsPerfectAlgebraic p k)).op ⋙
      yonedaGrpObj G₀.obj.X).obj U) := fun U =>
    ⟨fun a b => CartesianMonoidalCategory.toUnit_unique (X := U.unop.obj) a b⟩
  exact (nonempty_iso_of_subsingleton _ _ hL hR).some

end AlgebraicGeometry.PerfectUnipotentSanity

