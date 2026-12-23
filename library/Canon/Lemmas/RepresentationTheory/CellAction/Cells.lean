import Canon.Lemmas.RepresentationTheory.CellAction.Weights
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Module

/-!
# Cell rings, their solutions and twists of modules

`Cells Ω V` attaches to each vertex `v` a letter `π v`, a depth and an ideal of the polynomial
ring which the Demazure operator of its letter preserves; the quotient `CellRing v` is a cyclic
module `P v`. A solution of the ideal in a module `M` is a map `P v → M`; it is negligible if
every composite with a map `M → P v` has zero coefficient at `X (π v)`. Solutions modulo
negligible ones are the functor `Hom (P v, -)` of the cell quotient.

A twist at `t` of `M` is a module built like `R ⊗ M` over the invariants of the reflection at
`t`. At a vertex of letter `t` its cell functor is two copies of that of `M`: see
`IsTwist.solution_self`, `IsTwist.isSolution_self`, `IsTwist.negligible_self` and
`IsTwist.negligible_of_self`.
-/

open MvPolynomial

namespace CellAction

variable {k S : Type*} [Field k] [NeZero (2 : k)] [Fintype S] [DecidableEq S]

/-- Vertices with a letter, a depth and an ideal each, the ideal being stable under the Demazure
operator of the letter and lying in the kernels of the two functionals of its vertex. -/
structure Cells (Ω : Weights k S) (V : Type*) where
  π : V → S
  depth : V → ℤ
  ideal : V → Ideal (MvPolynomial S k)
  demazure_mem : ∀ v, ∀ q ∈ ideal v, Ω.demazure (π v) q ∈ ideal v
  constCoeff_ideal : ∀ v, ∀ q ∈ ideal v, constCoeff k q = 0
  linCoeff_ideal : ∀ v, ∀ q ∈ ideal v, linCoeff k (π v) q = 0

namespace Cells

variable {Ω : Weights k S} {V : Type*} (𝒞 : Cells Ω V)

/-- The ring of a vertex, the module `P v`. -/
abbrev CellRing (v : V) : Type _ := MvPolynomial S k ⧸ 𝒞.ideal v

/-- The quotient map onto the ring of a vertex. -/
noncomputable def cellMk (v : V) : MvPolynomial S k →+* 𝒞.CellRing v :=
  Ideal.Quotient.mk (𝒞.ideal v)

/-- The coefficient of the letter of a vertex on its ring. -/
noncomputable def cellLin (v : V) : 𝒞.CellRing v →+ k :=
  QuotientAddGroup.lift _ (linCoeff k (𝒞.π v)).toAddMonoidHom fun q h => 𝒞.linCoeff_ideal v q h

/-- The constant coefficient on the ring of a vertex. -/
noncomputable def cellConst (v : V) : 𝒞.CellRing v →+ k :=
  QuotientAddGroup.lift _ (constCoeff k).toAddMonoidHom fun q h => 𝒞.constCoeff_ideal v q h

@[simp]
theorem cellLin_mk (v : V) (p : MvPolynomial S k) :
    𝒞.cellLin v (𝒞.cellMk v p) = linCoeff k (𝒞.π v) p :=
  rfl

@[simp]
theorem cellConst_mk (v : V) (p : MvPolynomial S k) :
    𝒞.cellConst v (𝒞.cellMk v p) = constCoeff k p :=
  rfl

theorem cellMk_surjective (v : V) : Function.Surjective (𝒞.cellMk v) :=
  Ideal.Quotient.mk_surjective

theorem smul_cellMk (v : V) (r p : MvPolynomial S k) :
    r • 𝒞.cellMk v p = 𝒞.cellMk v (r * p) :=
  rfl

theorem cellLin_smul (v : V) (r : MvPolynomial S k) (q : 𝒞.CellRing v) :
    𝒞.cellLin v (r • q) =
      constCoeff k r * 𝒞.cellLin v q + linCoeff k (𝒞.π v) r * 𝒞.cellConst v q := by
  obtain ⟨p, rfl⟩ := 𝒞.cellMk_surjective v q
  rw [smul_cellMk, cellLin_mk, cellLin_mk, cellConst_mk, linCoeff_mul]

theorem cellConst_smul (v : V) (r : MvPolynomial S k) (q : 𝒞.CellRing v) :
    𝒞.cellConst v (r • q) = constCoeff k r * 𝒞.cellConst v q := by
  obtain ⟨p, rfl⟩ := 𝒞.cellMk_surjective v q
  rw [smul_cellMk, cellConst_mk, cellConst_mk, constCoeff_mul]

variable {M N : Type*} [AddCommGroup M] [Module (MvPolynomial S k) M] [AddCommGroup N]
  [Module (MvPolynomial S k) N]

/-- `m` is killed by the ideal of `v`: it is a map from the cyclic module of `v`. -/
def IsSolution (v : V) (m : M) : Prop := ∀ p ∈ 𝒞.ideal v, p • m = 0

/-- Every map to the cyclic module of `v` gives `m` a zero coefficient at the letter of `v`. -/
def Negligible (v : V) (m : M) : Prop :=
  ∀ g : M →ₗ[MvPolynomial S k] 𝒞.CellRing v, 𝒞.cellLin v (g m) = 0

variable {𝒞} {v : V}

namespace IsSolution

variable {m m' : M}

theorem map (h : 𝒞.IsSolution v m) (f : M →ₗ[MvPolynomial S k] N) :
    𝒞.IsSolution v (f m) := fun p hp => by rw [← map_smul, h p hp, map_zero]

theorem zero : 𝒞.IsSolution v (0 : M) := fun _ _ => smul_zero _

theorem add (h : 𝒞.IsSolution v m) (h' : 𝒞.IsSolution v m') :
    𝒞.IsSolution v (m + m') := fun p hp => by rw [smul_add, h p hp, h' p hp, add_zero]

theorem smul (h : 𝒞.IsSolution v m) (r : MvPolynomial S k) : 𝒞.IsSolution v (r • m) :=
  fun p hp => by rw [smul_comm, h p hp, smul_zero]

theorem neg (h : 𝒞.IsSolution v m) : 𝒞.IsSolution v (-m) := fun p hp => by
  rw [smul_neg, h p hp, neg_zero]

theorem sub (h : 𝒞.IsSolution v m) (h' : 𝒞.IsSolution v m') :
    𝒞.IsSolution v (m - m') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → M} (h : ∀ i ∈ s, 𝒞.IsSolution v (f i)) :
    𝒞.IsSolution v (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

end IsSolution

namespace Negligible

variable {m m' : M}

theorem map (h : 𝒞.Negligible v m) (f : M →ₗ[MvPolynomial S k] N) :
    𝒞.Negligible v (f m) := fun g => h (g ∘ₗ f)

theorem zero : 𝒞.Negligible v (0 : M) := fun g => by simp

theorem add (h : 𝒞.Negligible v m) (h' : 𝒞.Negligible v m') :
    𝒞.Negligible v (m + m') := fun g => by simp [h g, h' g]

theorem smul (h : 𝒞.Negligible v m) (r : MvPolynomial S k) : 𝒞.Negligible v (r • m) :=
  h.map (LinearMap.lsmul (MvPolynomial S k) M r)

theorem neg (h : 𝒞.Negligible v m) : 𝒞.Negligible v (-m) := by simpa using h.smul (-1)

theorem sub (h : 𝒞.Negligible v m) (h' : 𝒞.Negligible v m') :
    𝒞.Negligible v (m - m') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

end Negligible

end Cells

/-! ### Maps linear over the invariants and twists -/

namespace Weights

variable (Ω : Weights k S) {M N : Type*} [AddCommGroup M] [Module (MvPolynomial S k) M]
  [AddCommGroup N] [Module (MvPolynomial S k) N]

/-- An additive map linear over the polynomials fixed by the reflection at `t`. -/
def IsInvLinear (t : S) (g : M →+ N) : Prop :=
  ∀ r : MvPolynomial S k, Ω.refl t r = r → ∀ m, g (r • m) = r • g m

omit [NeZero (2 : k)] in
theorem isInvLinear_linearMap (t : S) (g : M →ₗ[MvPolynomial S k] N) :
    Ω.IsInvLinear t g.toAddMonoidHom := fun r _ m => g.map_smul r m

variable {Ω} in
omit [NeZero (2 : k)] in
theorem IsInvLinear.comp {t : S} {L : Type*} [AddCommGroup L] [Module (MvPolynomial S k) L]
    {g : M →+ N} {g' : N →+ L} (h' : Ω.IsInvLinear t g') (h : Ω.IsInvLinear t g) :
    Ω.IsInvLinear t (g'.comp g) := fun r hr m => by
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, h r hr, h' r hr]

/-- The linear map `m ↦ g (root • m) + root • g m` of a map linear over the invariants. -/
noncomputable def toLinear {t : S} (g : M →+ N) (hg : Ω.IsInvLinear t g) :
    M →ₗ[MvPolynomial S k] N where
  toFun m := g (Ω.root t • m) + Ω.root t • g m
  map_add' x y := by simp only [smul_add, map_add]; abel
  map_smul' r m := by
    have he := Ω.evenPart_invariant t r
    have ho := Ω.oddPart_invariant t r
    simp only [RingHom.id_apply]
    conv_lhs => rw [← Ω.evenPart_add_root_mul_oddPart t r]
    conv_rhs => rw [← Ω.evenPart_add_root_mul_oddPart t r]
    have e1 : Ω.root t • (Ω.evenPart t r + Ω.root t * Ω.oddPart t r) • m =
        Ω.evenPart t r • Ω.root t • m + (Ω.root t * Ω.root t) • Ω.oddPart t r • m := by module
    have e2 : (Ω.evenPart t r + Ω.root t * Ω.oddPart t r) • m =
        Ω.evenPart t r • m + Ω.oddPart t r • Ω.root t • m := by module
    rw [e1, e2, map_add, map_add, hg _ he, hg _ he, hg _ (Ω.root_sq_invariant t), hg _ ho,
      hg _ ho]
    module

theorem toLinear_apply {t : S} (g : M →+ N) (hg : Ω.IsInvLinear t g) (m : M) :
    Ω.toLinear g hg m = g (Ω.root t • m) + Ω.root t • g m :=
  rfl

/-- `u : M → N` exhibits `N` as `R ⊗ M` over the invariants of the reflection at `t`: it is linear
over them, and every element is uniquely `u x + root • u y`. -/
structure IsTwist (t : S) (u : M →+ N) : Prop where
  invLinear : Ω.IsInvLinear t u
  injective : ∀ x y, u x + Ω.root t • u y = 0 → x = 0 ∧ y = 0
  surjective : ∀ e, ∃ x y, u x + Ω.root t • u y = e

variable {Ω}

namespace IsTwist

variable {t : S} {u : M →+ N}

omit [NeZero (2 : k)] in
theorem smul_pair (h : Ω.IsTwist t u) {r a b : MvPolynomial S k}
    (hr : a + Ω.root t * b = r) (ha : Ω.refl t a = a) (hb : Ω.refl t b = b) (x y : M) :
    r • (u x + Ω.root t • u y) =
      u (a • x + ((Ω.root t * Ω.root t) * b) • y) + Ω.root t • u (b • x + a • y) := by
  have hc : Ω.refl t (Ω.root t * Ω.root t * b) = Ω.root t * Ω.root t * b := by
    rw [map_mul, Ω.root_sq_invariant, hb]
  rw [map_add, map_add, h.invLinear _ ha, h.invLinear _ hc, h.invLinear _ hb, h.invLinear _ ha,
    ← hr]
  module

omit [NeZero (2 : k)] in
theorem ext (h : Ω.IsTwist t u) {x y x' y' : M}
    (he : u x + Ω.root t • u y = u x' + Ω.root t • u y') : x = x' ∧ y = y' := by
  have := h.injective (x - x') (y - y') (by
    rw [map_sub, map_sub, smul_sub, sub_add_sub_comm, he, sub_self])
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

omit [NeZero (2 : k)] in
/-- An element of a twist killed by `a + root * b` gives two equations. -/
theorem eqs (h : Ω.IsTwist t u) {r a b : MvPolynomial S k}
    (hr : a + Ω.root t * b = r) (ha : Ω.refl t a = a) (hb : Ω.refl t b = b) {x y : M} :
    r • (u x + Ω.root t • u y) = 0 ↔
      a • x + ((Ω.root t * Ω.root t) * b) • y = 0 ∧ b • x + a • y = 0 := by
  rw [h.smul_pair hr ha hb]
  exact ⟨fun h0 => h.injective _ _ h0, fun ⟨h1, h2⟩ => by rw [h1, h2]; simp⟩

omit [NeZero (2 : k)] in
theorem eqs_invariant (h : Ω.IsTwist t u) {r : MvPolynomial S k}
    (hr : Ω.refl t r = r) {x y : M} :
    r • (u x + Ω.root t • u y) = 0 ↔ r • x = 0 ∧ r • y = 0 := by
  rw [h.eqs (a := r) (b := 0) (by simp) hr (map_zero _)]
  simp

omit [NeZero (2 : k)] in
theorem smul_eq_zero (h : Ω.IsTwist t u) {r a b : MvPolynomial S k} {x y : M}
    (hr : a + Ω.root t * b = r) (ha : Ω.refl t a = a) (hb : Ω.refl t b = b)
    (hax : a • x = 0) (hay : a • y = 0) (hbx : b • x = 0) (hby : b • y = 0) :
    r • (u x + Ω.root t • u y) = 0 :=
  (h.eqs hr ha hb).2 ⟨by rw [hax, mul_smul, hby]; simp, by rw [hbx, hay, add_zero]⟩

/-- The first coordinate in a twist. -/
noncomputable def fst (h : Ω.IsTwist t u) (e : N) : M := (h.surjective e).choose

/-- The second coordinate in a twist. -/
noncomputable def snd (h : Ω.IsTwist t u) (e : N) : M := (h.surjective e).choose_spec.choose

omit [NeZero (2 : k)] in
theorem fst_add_snd (h : Ω.IsTwist t u) (e : N) :
    u (h.fst e) + Ω.root t • u (h.snd e) = e :=
  (h.surjective e).choose_spec.choose_spec

omit [NeZero (2 : k)] in
theorem coord_pair (h : Ω.IsTwist t u) (x y : M) :
    h.fst (u x + Ω.root t • u y) = x ∧ h.snd (u x + Ω.root t • u y) = y :=
  h.ext (h.fst_add_snd _)

omit [NeZero (2 : k)] in
theorem coord_u (h : Ω.IsTwist t u) (x : M) : h.fst (u x) = x ∧ h.snd (u x) = 0 := by
  have := h.coord_pair x 0
  rwa [map_zero, smul_zero, add_zero] at this

omit [NeZero (2 : k)] in
theorem coord_add (h : Ω.IsTwist t u) (e e' : N) :
    h.fst (e + e') = h.fst e + h.fst e' ∧ h.snd (e + e') = h.snd e + h.snd e' :=
  h.ext (by rw [h.fst_add_snd, map_add, map_add, smul_add, add_add_add_comm, h.fst_add_snd,
    h.fst_add_snd])

omit [NeZero (2 : k)] in
theorem coord_map {M' N' : Type*} [AddCommGroup M'] [Module (MvPolynomial S k) M']
    [AddCommGroup N'] [Module (MvPolynomial S k) N'] {u' : M' →+ N'} (h : Ω.IsTwist t u)
    (h' : Ω.IsTwist t u') (f : M →ₗ[MvPolynomial S k] M') (F : N →ₗ[MvPolynomial S k] N')
    (hF : ∀ m, F (u m) = u' (f m)) (e : N) :
    h'.fst (F e) = f (h.fst e) ∧ h'.snd (F e) = f (h.snd e) :=
  h'.ext (by
    rw [h'.fst_add_snd]
    conv_lhs => rw [← h.fst_add_snd e]
    rw [map_add, map_smul, hF, hF])

omit [NeZero (2 : k)] in
theorem coord_smul (h : Ω.IsTwist t u) {r : MvPolynomial S k} (hr : Ω.refl t r = r) (e : N) :
    h.fst (r • e) = r • h.fst e ∧ h.snd (r • e) = r • h.snd e :=
  h.coord_map h (LinearMap.lsmul (MvPolynomial S k) M r) (LinearMap.lsmul (MvPolynomial S k) N r)
    (fun m => by simp [h.invLinear r hr]) e

/-- The map `g x + root • g y` on a twist. -/
noncomputable def lift (h : Ω.IsTwist t u) {L : Type*} [AddCommGroup L]
    [Module (MvPolynomial S k) L] (g : M →+ L) (hg : Ω.IsInvLinear t g) :
    N →ₗ[MvPolynomial S k] L where
  toFun e := g (h.fst e) + Ω.root t • g (h.snd e)
  map_add' e e' := by
    rw [(h.coord_add e e').1, (h.coord_add e e').2, map_add, map_add, smul_add,
      add_add_add_comm]
  map_smul' r e := by
    have he := Ω.evenPart_invariant t r
    have ho := Ω.oddPart_invariant t r
    have hd := Ω.evenPart_add_root_mul_oddPart t r
    have hc : Ω.refl t (Ω.root t * Ω.root t * Ω.oddPart t r) =
        Ω.root t * Ω.root t * Ω.oddPart t r := by
      rw [map_mul, Ω.root_sq_invariant, ho]
    obtain ⟨h1, h2⟩ := h.ext (x := h.fst (r • e)) (y := h.snd (r • e))
      (x' := Ω.evenPart t r • h.fst e + (Ω.root t * Ω.root t * Ω.oddPart t r) • h.snd e)
      (y' := Ω.oddPart t r • h.fst e + Ω.evenPart t r • h.snd e) (by
        rw [h.fst_add_snd, ← h.smul_pair hd he ho, h.fst_add_snd])
    rw [RingHom.id_apply, h1, h2, map_add, map_add, hg _ he, hg _ hc, hg _ ho, hg _ he]
    conv_rhs => rw [← hd]
    module

theorem lift_pair (h : Ω.IsTwist t u) {L : Type*} [AddCommGroup L]
    [Module (MvPolynomial S k) L] (g : M →+ L) (hg : Ω.IsInvLinear t g) (x y : M) :
    h.lift g hg (u x + Ω.root t • u y) = g x + Ω.root t • g y := by
  simp [lift, (h.coord_pair x y).1, (h.coord_pair x y).2]

end IsTwist

end Weights

/-! ### The cell functor of a twist at a vertex of that letter -/

namespace Cells

variable {Ω : Weights k S} {V : Type*} {𝒞 : Cells Ω V} {M N : Type*} [AddCommGroup M]
  [Module (MvPolynomial S k) M] [AddCommGroup N] [Module (MvPolynomial S k) N]
  {v : V} {t : S} {u : M →+ N}

/-- Negligibility in a twist, in coordinates. -/
theorem negligible_twist_iff (h : Ω.IsTwist t u) {x y : M} :
    𝒞.Negligible v (u x + Ω.root t • u y) ↔
      ∀ g : M →+ 𝒞.CellRing v, Ω.IsInvLinear t g →
        𝒞.cellLin v (g x + Ω.root t • g y) = 0 := by
  constructor
  · intro hn g hg
    have := hn (h.lift g hg)
    rwa [h.lift_pair] at this
  · intro hn G
    have := hn (G.toAddMonoidHom.comp u) fun r hr m => by
      simp [h.invLinear r hr]
    simpa using this

variable (𝒞) in
/-- The Demazure operator of the letter of a vertex on its ring. -/
noncomputable def cellDemazure (v : V) : 𝒞.CellRing v →+ 𝒞.CellRing v :=
  QuotientAddGroup.map _ _ (Ω.demazure (𝒞.π v)).toAddMonoidHom fun q hq => 𝒞.demazure_mem v q hq

theorem cellDemazure_mk (v : V) (q : MvPolynomial S k) :
    𝒞.cellDemazure v (𝒞.cellMk v q) = 𝒞.cellMk v (Ω.demazure (𝒞.π v) q) :=
  rfl

theorem isInvLinear_cellDemazure (v : V) : Ω.IsInvLinear (𝒞.π v) (𝒞.cellDemazure v) := by
  intro r hr q
  obtain ⟨p, rfl⟩ := 𝒞.cellMk_surjective v q
  rw [smul_cellMk, cellDemazure_mk, cellDemazure_mk, smul_cellMk,
    Ω.demazure_mul_of_invariant hr]

theorem cellLin_cellDemazure (v : V) (q : 𝒞.CellRing v) :
    𝒞.cellLin v (𝒞.cellDemazure v q) = 0 := by
  obtain ⟨p, rfl⟩ := 𝒞.cellMk_surjective v q
  rw [cellDemazure_mk, cellLin_mk, Ω.linCoeff_demazure]

theorem cellConst_cellDemazure (v : V) (q : 𝒞.CellRing v) :
    𝒞.cellConst v (𝒞.cellDemazure v q) = 𝒞.cellLin v q := by
  obtain ⟨p, rfl⟩ := 𝒞.cellMk_surjective v q
  rw [cellDemazure_mk, cellConst_mk, cellLin_mk, Ω.constCoeff_demazure]

/-- A twist at the letter of `v` has two copies of the solutions at `v`. -/
theorem solution_self (h : Ω.IsTwist (𝒞.π v) u) {x y : M}
    (he : 𝒞.IsSolution v (u x + Ω.root (𝒞.π v) • u y)) :
    𝒞.IsSolution v x ∧ 𝒞.IsSolution v y := by
  have ho : ∀ f ∈ 𝒞.ideal v, Ω.oddPart (𝒞.π v) f • x = 0 ∧ Ω.oddPart (𝒞.π v) f • y = 0 :=
    fun f hf => (h.eqs_invariant (Ω.oddPart_invariant _ f)).1
      (he _ (Ideal.mul_mem_left _ _ (𝒞.demazure_mem v f hf)))
  have key : ∀ f ∈ 𝒞.ideal v, f • x = 0 ∧ f • y = 0 := fun f hf => by
    obtain ⟨hox, hoy⟩ := ho f hf
    obtain ⟨h1, h2⟩ := (h.eqs (Ω.evenPart_add_root_mul_oddPart _ f)
      (Ω.evenPart_invariant _ f) (Ω.oddPart_invariant _ f)).1 (he f hf)
    rw [hox, zero_add] at h2
    rw [mul_smul, hoy, smul_zero, add_zero] at h1
    rw [← Ω.evenPart_add_root_mul_oddPart (𝒞.π v) f, add_smul, add_smul, mul_smul, mul_smul, h1,
      h2, hox, hoy, smul_zero, add_zero]
    exact ⟨rfl, rfl⟩
  exact ⟨fun f hf => (key f hf).1, fun f hf => (key f hf).2⟩

/-- Two solutions at `v` make one in a twist at the letter of `v`. -/
theorem isSolution_self (h : Ω.IsTwist (𝒞.π v) u) {x y : M} (hx : 𝒞.IsSolution v x)
    (hy : 𝒞.IsSolution v y) : 𝒞.IsSolution v (u x + Ω.root (𝒞.π v) • u y) := by
  intro f hf
  have ho : Ω.oddPart (𝒞.π v) f ∈ 𝒞.ideal v :=
    Ideal.mul_mem_left _ _ (𝒞.demazure_mem v f hf)
  have he : Ω.evenPart (𝒞.π v) f ∈ 𝒞.ideal v := by
    rw [eq_sub_of_add_eq (Ω.evenPart_add_root_mul_oddPart (𝒞.π v) f)]
    exact sub_mem hf (Ideal.mul_mem_left _ _ ho)
  exact h.smul_eq_zero (Ω.evenPart_add_root_mul_oddPart _ f) (Ω.evenPart_invariant _ f)
    (Ω.oddPart_invariant _ f) (hx _ he) (hy _ he) (hx _ ho) (hy _ ho)

theorem isSolution_u (h : Ω.IsTwist (𝒞.π v) u) {x : M} (hx : 𝒞.IsSolution v x) :
    𝒞.IsSolution v (u x) := by
  simpa using isSolution_self h hx IsSolution.zero

/-- A twist at the letter of `v` is negligible at `v` if both coordinates are. -/
theorem negligible_self (h : Ω.IsTwist (𝒞.π v) u) {x y : M} (hx : 𝒞.Negligible v x)
    (hy : 𝒞.Negligible v y) : 𝒞.Negligible v (u x + Ω.root (𝒞.π v) • u y) := by
  rw [negligible_twist_iff h]
  intro g hg
  have hD : Ω.IsInvLinear (𝒞.π v) ((𝒞.cellDemazure v).comp g) :=
    (isInvLinear_cellDemazure v).comp hg
  have hA : ∀ m, 𝒞.Negligible v m → 𝒞.cellLin v (g m) = 0 := fun m hm => by
    have := hm (Ω.toLinear _ hD)
    simp only [Weights.toLinear_apply, AddMonoidHom.coe_comp, Function.comp_apply, map_add,
      cellLin_cellDemazure, cellLin_smul, cellConst_cellDemazure, Weights.constCoeff_root,
      Weights.linCoeff_root, Ω.entry_self, zero_mul, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hB : 𝒞.cellConst v (g y) = 0 := by
    have h1 := hy (Ω.toLinear g hg)
    have h2 := hy ((X (𝒞.π v) : MvPolynomial S k) • Ω.toLinear _ hD)
    simp only [Weights.toLinear_apply, LinearMap.smul_apply, AddMonoidHom.coe_comp,
      Function.comp_apply, map_add, cellLin_smul, cellConst_smul, cellConst_cellDemazure,
      Weights.constCoeff_root, Weights.linCoeff_root, Ω.entry_self, zero_mul, zero_add,
      constCoeff_X, linCoeff_X, if_true, one_mul, add_zero] at h1 h2
    rw [h2, zero_add] at h1
    exact (mul_eq_zero.1 h1).resolve_left two_ne_zero
  simp [hA x hx, cellLin_smul, Weights.constCoeff_root, Weights.linCoeff_root, hB]

theorem negligible_u (h : Ω.IsTwist (𝒞.π v) u) {x : M} (hx : 𝒞.Negligible v x) :
    𝒞.Negligible v (u x) := by
  simpa using negligible_self h hx Negligible.zero

/-- Both coordinates are negligible if a twist at the letter of `v` is. -/
theorem negligible_of_self (h : Ω.IsTwist (𝒞.π v) u) {x y : M}
    (he : 𝒞.Negligible v (u x + Ω.root (𝒞.π v) • u y)) :
    𝒞.Negligible v x ∧ 𝒞.Negligible v y := by
  rw [negligible_twist_iff h] at he
  have hD : ∀ g : M →ₗ[MvPolynomial S k] 𝒞.CellRing v,
      Ω.IsInvLinear (𝒞.π v) ((𝒞.cellDemazure v).comp g.toAddMonoidHom) := fun g =>
    (isInvLinear_cellDemazure v).comp (Ω.isInvLinear_linearMap (𝒞.π v) g)
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have hXD : Ω.IsInvLinear (𝒞.π v)
        ((DistribSMul.toAddMonoidHom (𝒞.CellRing v) (X (𝒞.π v) : MvPolynomial S k)).comp
          ((𝒞.cellDemazure v).comp g.toAddMonoidHom)) := fun r hr m => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, DistribSMul.toAddMonoidHom_apply,
        LinearMap.toAddMonoidHom_coe, map_smul, isInvLinear_cellDemazure v r hr]
      exact smul_comm _ _ _
    have := he _ hXD
    simpa [cellLin_smul, cellConst_smul, Weights.constCoeff_root, Weights.linCoeff_root,
      linCoeff_X, cellConst_cellDemazure] using this
  · have := he _ (hD g)
    simp [cellLin_smul, Weights.constCoeff_root, Weights.linCoeff_root, cellLin_cellDemazure,
      cellConst_cellDemazure, Ω.entry_self] at this
    exact this.resolve_left two_ne_zero

end Cells

end CellAction
