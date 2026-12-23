import Canon.ModularExtension.Action
import Canon.ModularExtension.Product.Sanity
import Canon.ModularExtension.ProductGroup
import Canon.Lemmas.ModularExtension.Sixteen.CentralChargeOfInvariant
import Canon.Lemmas.ModularExtension.Sixteen.ClassGroup
import Canon.Lemmas.ModularExtension.Sixteen.ClassProduct
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# Tests for the action of the modular extensions of super vector spaces

`TensorCat.IsMextAction act` says that `act` is the action of `Mext(sVec)` on `Mext(B)`: the
class of `N` sends the class of `M` to the class of the product of `M` and `N` over `sVec`.

Tests for any braided category `B`:

* at most one map is the action;
* an action exists exactly when every two modular extensions have a product and the class of a
  product depends only on the classes of the factors;
* if `B` has a modular extension and an action exists, the Müger centre of `B` is the image of
  a braided full embedding of `sVec`: the setting of the source;
* a category with trivial Müger centre that has a modular extension has no action; the category
  of finite-dimensional Hilbert spaces, a modular extension of itself, is one;
* when `B` has no modular extension, every map of the empty set `Mext(B)` is the action.

Tests for `B = sVec`, which is super-modular, where the action is the multiplication of the
group `Mext(sVec)`:

* the action exists;
* the braiding invariant of an extension of the class `[N]·[M]` is the product of the
  invariants of `M` and `N`, and so is its multiplicative central charge, for positive
  spherical structures;
* on the sixteen standard extensions `std ξ`, one of each class, the action multiplies the
  sixteenth roots of unity `ξ`;
* it is commutative and associative, the class of `std 1` acts as the identity, and for two
  classes exactly one class carries the first to the second;
* the class of a primitive sixteenth root of unity has order sixteen: its `k`-th iterate fixes
  a class exactly when `16` divides `k`;
* the toric code, the Drinfeld centre of `sVec`, acts as the identity; the three fermion
  category has a different class, acts without fixed points, and its square acts as the
  identity;
* the second projection, the first projection and the inverse action, which carries
  `[N]·[M]` back to `[M]`, are not the action;
* the link with the group structure of `Mext(sVec)` (`TensorCat.Mext.productCommGroup`): the
  action of `Mext(sVec)` on itself is the multiplication of that group, and such a group
  structure exists.
-/

namespace TensorCat

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace MextActionSanity

open CategoryTheory MonoidalCategory

universe u

/-! ### Any braided category -/

section General

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] {act act' : Mext SVec.1 → Mext B → Mext B}

/-- At most one map is the action of `Mext(sVec)` on `Mext(B)`. -/
theorem eq_of_isMextAction (h : IsMextAction act) (h' : IsMextAction act') : act = act' := by
  funext g x
  induction g using Quot.ind with | _ N => ?_
  induction x using Quot.ind with | _ M => ?_
  obtain ⟨P, hP⟩ := h.1 N M
  exact (h.2 N M P hP).trans (h'.2 N M P hP).symm

/-- An action of `Mext(sVec)` on `Mext(B)` exists exactly when a modular extension of `B` and
one of `sVec` always have a product and the class of a product depends only on the classes of
its two factors. -/
theorem exists_isMextAction_iff :
    (∃ act : Mext SVec.1 → Mext B → Mext B, IsMextAction act) ↔
      (∀ (M : ModularExtension B) (N : ModularExtension SVec.1),
        ∃ P : ModularExtension B, IsProductOverSVec M N P) ∧
      ∀ (M M' : ModularExtension B) (N N' : ModularExtension SVec.1) (P P' : ModularExtension B),
        Mext.mk M = Mext.mk M' → Mext.mk N = Mext.mk N' → IsProductOverSVec M N P →
          IsProductOverSVec M' N' P' → Mext.mk P = Mext.mk P' := by
  classical
  constructor
  · rintro ⟨act, h⟩
    refine ⟨fun M N => h.1 N M, fun M M' N N' P P' eM eN hP hP' => ?_⟩
    rw [← h.2 N M P hP, ← h.2 N' M' P' hP', eM, eN]
  · rintro ⟨hex, hwd⟩
    have hrep : ∀ (g : Mext SVec.1) (x : Mext B), ∃ y : Mext B,
        ∀ (N : ModularExtension SVec.1) (M P : ModularExtension B), Mext.mk N = g →
          Mext.mk M = x → IsProductOverSVec M N P → y = Mext.mk P := by
      intro g x
      induction g using Quot.ind with | _ N₀ => ?_
      induction x using Quot.ind with | _ M₀ => ?_
      obtain ⟨P₀, hP₀⟩ := hex M₀ N₀
      exact ⟨Mext.mk P₀, fun N M P eN eM hP => hwd M₀ M N₀ N P₀ P eM.symm eN.symm hP₀ hP⟩
    exact ⟨fun g x => (hrep g x).choose, fun N M => hex M N,
      fun N M P hP => (hrep (Mext.mk N) (Mext.mk M)).choose_spec N M P rfl rfl hP⟩

/-- If `B` has a modular extension and an action of `Mext(sVec)` on `Mext(B)` exists, then the
Müger centre of `B` is a copy of `sVec`: the essential image of a linear braided full embedding
of `sVec` in `B`. -/
theorem exists_embedding_of_isMextAction (h : IsMextAction act) (M : ModularExtension B) :
    ∃ (η : SVec.1 ⥤ B) (_ : η.Braided),
      η.Additive ∧ η.Linear ℂ ∧ η.Full ∧ η.Faithful ∧ mugerCenter B = η.essImage := by
  obtain ⟨P, η, hη, h1, h2, h3, h4, h5, -⟩ := h.1 toricSVecExtension M
  exact ⟨η, hη, h1, h2, h3, h4, h5⟩

/-- A braided category with trivial Müger centre that has a modular extension has no action of
`Mext(sVec)` on its modular extensions: it has no fermion to condense. -/
theorem not_isMextAction_of_hasTrivialMugerCenter (hB : HasTrivialMugerCenter B)
    (M : ModularExtension B) : ¬ IsMextAction act := fun h => by
  obtain ⟨P, hP⟩ := h.1 toricSVecExtension M
  exact not_isProductOverSVec_of_hasTrivialMugerCenter hB _ _ _ hP

/-- When `B` has no modular extension, the set `Mext(B)` is empty and every map is the
action. -/
theorem isMextAction_of_isEmpty (hB : IsEmpty (ModularExtension B)) : IsMextAction act :=
  ⟨fun _ M => hB.elim M, fun _ M => hB.elim M⟩

end General

/-- No map is an action of `Mext(sVec)` on the classes of modular extensions of the category of
finite-dimensional Hilbert spaces, a unitary modular category, which is a modular extension of
itself and is not super-modular. -/
theorem not_isMextAction_fdHilb (act : Mext SVec.1 → Mext FdHilb → Mext FdHilb) :
    ¬ IsMextAction act :=
  haveI := UnitarySanity.isUnitaryModular_fdHilb
  not_isMextAction_of_hasTrivialMugerCenter FdHilb.hasTrivialMugerCenter
    (ModularExtension.self FdHilb)

/-! ### Super vector spaces -/

section SVec

open Sixteen

variable {act : Mext SVec.1 → Mext SVec.1 → Mext SVec.1}

/-- The action of `Mext(sVec)` on itself exists. -/
theorem exists_isMextAction_sVec :
    ∃ act : Mext SVec.1 → Mext SVec.1 → Mext SVec.1, IsMextAction act := by
  refine exists_isMextAction_iff.2 ⟨exists_isProductOverSVec,
    fun M M' N N' P P' eM eN hP hP' => ?_⟩
  obtain ⟨ξ₁, h₁⟩ := exists_eq_mk_std (Mext.mk M)
  obtain ⟨ξ₂, h₂⟩ := exists_eq_mk_std (Mext.mk N)
  have h16 : (ξ₁.1 * ξ₂.1) ^ 16 = 1 := by rw [mul_pow, ξ₁.2, ξ₂.2, one_mul]
  exact (mk_eq_mk_std_of_isProductOverSVec (ξ₃ := ⟨_, h16⟩) hP h₁ h₂ rfl).trans
    (mk_eq_mk_std_of_isProductOverSVec (ξ₃ := ⟨_, h16⟩) hP' (eM ▸ h₁) (eN ▸ h₂) rfl).symm

/-- The braiding invariant of an extension of the class `[N]·[M]` is the product of the
braiding invariants of `M` and `N`. -/
theorem isInvariant_mul_of_isMextAction (h : IsMextAction act) {N M P : ModularExtension SVec.1}
    (e : act (Mext.mk N) (Mext.mk M) = Mext.mk P) {ν μ : ℂ} (hN : IsInvariant N.ι ν)
    (hM : IsInvariant M.ι μ) : IsInvariant P.ι (μ * ν) := by
  obtain ⟨P', hP'⟩ := h.1 N M
  exact (isInvariant_mul_of_isProductOverSVec hP' hM hN).of_mk_eq ((h.2 N M P' hP').symm.trans e)

/-- The multiplicative central charge of an extension of the class `[N]·[M]`, for positive
spherical structures on the three extensions, is the product of the central charges of `N` and
`M`. -/
theorem centralCharge_mul_of_isMextAction (h : IsMextAction act) {N M P : ModularExtension SVec.1}
    (e : act (Mext.mk N) (Mext.mk M) = Mext.mk P) [RightRigidCategory N.carrier]
    [PivotalCategoryB N.carrier] [RightRigidCategory M.carrier] [PivotalCategoryB M.carrier]
    [RightRigidCategory P.carrier] [PivotalCategoryB P.carrier]
    (hN : IsPositiveSpherical maxCyclotomicReal.toReal N.carrier)
    (hM : IsPositiveSpherical maxCyclotomicReal.toReal M.carrier)
    (hP : IsPositiveSpherical maxCyclotomicReal.toReal P.carrier) :
    centralCharge (RingHom.id ℂ) (pivotalTwist P.carrier pivotalIso pivotalIso_naturality) =
      centralCharge (RingHom.id ℂ) (pivotalTwist N.carrier pivotalIso pivotalIso_naturality) *
        centralCharge (RingHom.id ℂ) (pivotalTwist M.carrier pivotalIso pivotalIso_naturality) := by
  obtain ⟨ν, hν⟩ := N.isMinimalExtension.exists_isInvariant
  obtain ⟨μ, hμ⟩ := M.isMinimalExtension.exists_isInvariant
  rw [N.isMinimalExtension.centralCharge_eq_of_isInvariant hN hν,
    M.isMinimalExtension.centralCharge_eq_of_isInvariant hM hμ,
    P.isMinimalExtension.centralCharge_eq_of_isInvariant hP
      (isInvariant_mul_of_isMextAction h e hν hμ), mul_comm]

/-- On the standard extensions the action multiplies the sixteenth roots of unity:
`[std ξ₁]·[std ξ₂] = [std (ξ₁ ξ₂)]`. -/
theorem act_mk_std (h : IsMextAction act) {ξ₁ ξ₂ ξ₃ : {ξ : ℂ // ξ ^ 16 = 1}}
    (h₃ : ξ₃.1 = ξ₁.1 * ξ₂.1) :
    act (Mext.mk (std ξ₁)) (Mext.mk (std ξ₂)) = Mext.mk (std ξ₃) := by
  obtain ⟨P, hP⟩ := h.1 (std ξ₁) (std ξ₂)
  rw [h.2 _ _ _ hP]
  exact mk_eq_mk_std_of_isProductOverSVec hP rfl rfl (by rw [h₃, mul_comm])

/-- The standard extensions `std ξ`, for the sixteen sixteenth roots of unity `ξ`, represent
every class of `Mext(sVec)`, each once. -/
theorem bijective_mk_std :
    Function.Bijective fun ξ : {ξ : ℂ // ξ ^ 16 = 1} => Mext.mk (std ξ) :=
  ⟨mk_std_injective, fun x => (exists_eq_mk_std x).imp fun _ h => h.symm⟩

/-- The action of `Mext(sVec)` on itself is commutative. -/
theorem act_comm (h : IsMextAction act) (g x : Mext SVec.1) : act g x = act x g := by
  obtain ⟨ξ₁, rfl⟩ := exists_eq_mk_std g
  obtain ⟨ξ₂, rfl⟩ := exists_eq_mk_std x
  have h16 : (ξ₁.1 * ξ₂.1) ^ 16 = 1 := by rw [mul_pow, ξ₁.2, ξ₂.2, one_mul]
  rw [act_mk_std h (ξ₃ := ⟨_, h16⟩) rfl, act_mk_std h (ξ₃ := ⟨_, h16⟩) (mul_comm _ _)]

/-- The action of `Mext(sVec)` on itself is associative: `[N]·([N']·[M]) = ([N]·[N'])·[M]`. -/
theorem act_assoc (h : IsMextAction act) (g g' x : Mext SVec.1) :
    act g (act g' x) = act (act g g') x := by
  obtain ⟨ξ₁, rfl⟩ := exists_eq_mk_std g
  obtain ⟨ξ₂, rfl⟩ := exists_eq_mk_std g'
  obtain ⟨ξ₃, rfl⟩ := exists_eq_mk_std x
  have h₁₂ : (ξ₁.1 * ξ₂.1) ^ 16 = 1 := by rw [mul_pow, ξ₁.2, ξ₂.2, one_mul]
  have h₂₃ : (ξ₂.1 * ξ₃.1) ^ 16 = 1 := by rw [mul_pow, ξ₂.2, ξ₃.2, one_mul]
  have h₁₂₃ : (ξ₁.1 * ξ₂.1 * ξ₃.1) ^ 16 = 1 := by rw [mul_pow, h₁₂, ξ₃.2, one_mul]
  rw [act_mk_std h (ξ₃ := ⟨_, h₂₃⟩) rfl, act_mk_std h (ξ₃ := ⟨_, h₁₂⟩) rfl,
    act_mk_std h (ξ₃ := ⟨_, h₁₂₃⟩) (mul_assoc _ _ _), act_mk_std h (ξ₃ := ⟨_, h₁₂₃⟩) rfl]

/-- The class of the standard extension `std 1` acts as the identity. -/
theorem act_mk_std_one (h : IsMextAction act) (x : Mext SVec.1) :
    act (Mext.mk (std ⟨1, one_pow 16⟩)) x = x := by
  obtain ⟨ξ, rfl⟩ := exists_eq_mk_std x
  exact act_mk_std h (one_mul _).symm

/-- The action of `Mext(sVec)` on itself is free and transitive: for two classes exactly one
class carries the first to the second. -/
theorem existsUnique_act_eq (h : IsMextAction act) (x y : Mext SVec.1) :
    ∃! g : Mext SVec.1, act g x = y := by
  obtain ⟨ξ₁, rfl⟩ := exists_eq_mk_std x
  obtain ⟨ξ₂, rfl⟩ := exists_eq_mk_std y
  have h0 : ξ₁.1 ≠ 0 := fun h0 => by simpa [h0] using ξ₁.2
  have h16 : (ξ₂.1 * ξ₁.1⁻¹) ^ 16 = 1 := by rw [mul_pow, inv_pow, ξ₁.2, ξ₂.2, inv_one, one_mul]
  have hv : ξ₂.1 = ξ₂.1 * ξ₁.1⁻¹ * ξ₁.1 := by rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]
  refine ⟨Mext.mk (std ⟨_, h16⟩), act_mk_std h hv, fun g hg => ?_⟩
  obtain ⟨ξ, rfl⟩ := exists_eq_mk_std g
  have h16' : (ξ.1 * ξ₁.1) ^ 16 = 1 := by rw [mul_pow, ξ.2, ξ₁.2, one_mul]
  rw [act_mk_std h (ξ₃ := ⟨_, h16'⟩) rfl] at hg
  have e : ξ.1 * ξ₁.1 = ξ₂.1 := congrArg Subtype.val (mk_std_injective hg)
  have e' : ξ = ⟨ξ₂.1 * ξ₁.1⁻¹, h16⟩ :=
    Subtype.ext (show ξ.1 = ξ₂.1 * ξ₁.1⁻¹ by rw [← e, mul_assoc, mul_inv_cancel₀ h0, mul_one])
  rw [e']

/-- Iterating the action of the class of `std ζ` multiplies by the powers of `ζ`. -/
theorem iterate_act_mk_std (h : IsMextAction act) (ζ ξ : {ξ : ℂ // ξ ^ 16 = 1}) (k : ℕ)
    (ξ' : {ξ : ℂ // ξ ^ 16 = 1}) (h' : ξ'.1 = ζ.1 ^ k * ξ.1) :
    (act (Mext.mk (std ζ)))^[k] (Mext.mk (std ξ)) = Mext.mk (std ξ') := by
  induction k generalizing ξ' with
  | zero =>
    have e : ξ' = ξ := Subtype.ext (by rw [h', pow_zero, one_mul])
    rw [Function.iterate_zero, id_eq, e]
  | succ k ih =>
    have h16 : (ζ.1 ^ k * ξ.1) ^ 16 = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, ζ.2, one_pow, ξ.2, one_mul]
    rw [Function.iterate_succ_apply', ih ⟨_, h16⟩ rfl]
    exact act_mk_std h (by rw [h', pow_succ]; ring)

/-- The class of a primitive sixteenth root of unity acts with order sixteen: the `k`-th
iterate of the action of `std ζ`, where `ζ ^ 8 = -1`, fixes a class exactly when `16` divides
`k`.  So `Mext(sVec)` acts on itself as a cyclic group of order sixteen. -/
theorem iterate_act_mk_std_eq_iff (h : IsMextAction act) (ζ : {ξ : ℂ // ξ ^ 16 = 1})
    (hζ : ζ.1 ^ 8 = -1) (x : Mext SVec.1) (k : ℕ) :
    (act (Mext.mk (std ζ)))^[k] x = x ↔ 16 ∣ k := by
  obtain ⟨ξ, rfl⟩ := exists_eq_mk_std x
  have h0 : ξ.1 ≠ 0 := fun h0 => by simpa [h0] using ξ.2
  have h16 : (ζ.1 ^ k * ξ.1) ^ 16 = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul, ζ.2, one_pow, ξ.2, one_mul]
  have hord : orderOf ζ.1 = 16 := by
    have h2 : orderOf ζ.1 = 2 ^ (3 + 1) := by
      refine orderOf_eq_prime_pow ?_ ?_
      · rw [show (2 : ℕ) ^ 3 = 8 by norm_num, hζ]
        norm_num
      · rw [show (2 : ℕ) ^ (3 + 1) = 16 by norm_num]
        exact ζ.2
    rw [h2]
    norm_num
  have hdvd : 16 ∣ k ↔ ζ.1 ^ k = 1 := by
    have hk := orderOf_dvd_iff_pow_eq_one (x := ζ.1) (n := k)
    rwa [hord] at hk
  rw [iterate_act_mk_std h ζ ξ k ⟨_, h16⟩ rfl, hdvd]
  constructor
  · intro e
    have e' : ζ.1 ^ k * ξ.1 = ξ.1 := congrArg Subtype.val (mk_std_injective e)
    exact mul_right_cancel₀ h0 (e'.trans (one_mul _).symm)
  · intro e
    have e' : (⟨ζ.1 ^ k * ξ.1, h16⟩ : {ξ : ℂ // ξ ^ 16 = 1}) = ξ :=
      Subtype.ext (show ζ.1 ^ k * ξ.1 = ξ.1 by rw [e, one_mul])
    rw [e']

/-- The toric code and the three fermion category have different classes in `Mext(sVec)`: the
first has a boson and the second has none. -/
theorem mk_toric_ne_mk_threeFermion :
    Mext.mk toricSVecExtension ≠ Mext.mk threeFermionSVecExtension := fun h =>
  VecG.not_exists_boson_threeFermion ℂ two_ne_zero
    ((ModularExtension.exists_boson_iff_of_mk_eq h).1 (VecG.exists_boson_toric ℂ))

/-- The values of the action on the classes of the toric code `T` and of the three fermion
category `F`: `[T]·[T] = [T]`, `[F]·[T] = [F]`, `[T]·[F] = [F]` and `[F]·[F] = [T]`. -/
theorem act_toric_threeFermion (h : IsMextAction act) :
    act (Mext.mk toricSVecExtension) (Mext.mk toricSVecExtension) = Mext.mk toricSVecExtension ∧
      act (Mext.mk threeFermionSVecExtension) (Mext.mk toricSVecExtension) =
        Mext.mk threeFermionSVecExtension ∧
      act (Mext.mk toricSVecExtension) (Mext.mk threeFermionSVecExtension) =
        Mext.mk threeFermionSVecExtension ∧
      act (Mext.mk threeFermionSVecExtension) (Mext.mk threeFermionSVecExtension) =
        Mext.mk toricSVecExtension :=
  ⟨h.2 _ _ _ isProductOverSVec_toric_toric, h.2 _ _ _ isProductOverSVec_toric_threeFermion,
    h.2 _ _ _ isProductOverSVec_threeFermion_toric,
    h.2 _ _ _ isProductOverSVec_threeFermion_threeFermion⟩

/-- The class of the toric code, the Drinfeld centre of `sVec`, acts as the identity. -/
theorem act_mk_toric (h : IsMextAction act) (x : Mext SVec.1) :
    act (Mext.mk toricSVecExtension) x = x := by
  obtain ⟨g, hg, -⟩ := existsUnique_act_eq h (Mext.mk toricSVecExtension) x
  rw [← hg, act_comm h g, act_assoc h, (act_toric_threeFermion h).1]

/-- The class of the three fermion category acts without fixed points, and its square acts as
the identity. -/
theorem act_mk_threeFermion (h : IsMextAction act) (x : Mext SVec.1) :
    act (Mext.mk threeFermionSVecExtension) x ≠ x ∧
      act (Mext.mk threeFermionSVecExtension) (act (Mext.mk threeFermionSVecExtension) x) =
        x := by
  refine ⟨fun e => mk_toric_ne_mk_threeFermion ?_, ?_⟩
  · exact ((existsUnique_act_eq h x x).unique (act_mk_toric h x) e)
  · rw [act_assoc h, (act_toric_threeFermion h).2.2.2, act_mk_toric h]

/-- The second projection, under which every class of `Mext(sVec)` would act as the identity,
is not the action. -/
theorem not_isMextAction_snd : ¬ IsMextAction fun _ x : Mext SVec.1 => x := fun h =>
  mk_toric_ne_mk_threeFermion (act_toric_threeFermion h).2.1

/-- The first projection is not the action of `Mext(sVec)` on itself. -/
theorem not_isMextAction_fst : ¬ IsMextAction fun g _ : Mext SVec.1 => g := fun h =>
  mk_toric_ne_mk_threeFermion (act_toric_threeFermion h).2.2.1

/-- The inverse action, a map that carries `[N]·[M]` back to `[M]`, is not the action: the
class of `std i` does not act as an involution. -/
theorem not_isMextAction_of_leftInverse (h : IsMextAction act)
    {act' : Mext SVec.1 → Mext SVec.1 → Mext SVec.1} (h' : ∀ g x, act' g (act g x) = x) :
    ¬ IsMextAction act' := fun ha => by
  have hI : Complex.I ^ 16 = 1 := by
    rw [show 16 = 4 * 4 by norm_num, pow_mul, Complex.I_pow_four, one_pow]
  have h1 : (-1 : ℂ) ^ 16 = 1 := by norm_num
  have e := h' (Mext.mk (std ⟨Complex.I, hI⟩)) (Mext.mk (std ⟨1, one_pow 16⟩))
  rw [← eq_of_isMextAction h ha, act_mk_std h (ξ₃ := ⟨Complex.I, hI⟩) (mul_one _).symm,
    act_mk_std h (ξ₃ := ⟨-1, h1⟩) (by simp)] at e
  have e' : (-1 : ℂ) = 1 := congrArg Subtype.val (mk_std_injective e)
  norm_num at e'

section

attribute [local instance] Mext.productCommGroup

/-- Link with the group `Mext(sVec)` (`TensorCat.Mext.productCommGroup`): multiplication in the
group is the action of `Mext(sVec)` on itself. -/
theorem isMextAction_mul : IsMextAction fun g x : Mext SVec.1 => g * x :=
  ⟨fun N M => exists_isProductOverSVec M N,
    fun _ _ _ hP => (mul_comm _ _).trans (Mext.productClass_mk hP)⟩

/-- Conversely the action of `Mext(sVec)` on itself is the multiplication of the group
`Mext(sVec)`, so it is an action of that group: the identity acts as the identity and a
product acts as the composite. -/
theorem act_eq_mul (h : IsMextAction act) :
    (∀ g x, act g x = g * x) ∧ (∀ x, act 1 x = x) ∧
      ∀ g g' x, act (g * g') x = act g (act g' x) := by
  have e : ∀ g x, act g x = g * x := fun g x =>
    congrFun (congrFun (eq_of_isMextAction h isMextAction_mul) g) x
  exact ⟨e, fun x => by rw [e, one_mul], fun g g' x => by rw [e, e, e, mul_assoc]⟩

end

end SVec

end MextActionSanity

end TensorCat
