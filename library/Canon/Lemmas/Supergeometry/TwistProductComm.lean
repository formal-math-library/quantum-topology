/-
Commutativity, associativity, naturality and unit of the products of twist sections.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Supergeometry.SignRule
import Canon.Lemmas.Supergeometry.TwistMul
import Canon.Supergeometry.EuclideanLine.Twist

/-!
# The monoidal laws of the twists of dimension `0|1`

The products of sections of the twist on disjoint unions are graded commutative, associative and
natural, and the sections on an empty family are the functions on the parameters.

## Main results

* `Supermanifold.OddFamily.TwistSection.IsProduct.comm`: sections that pass each other.
* `Supermanifold.OddFamily.TwistSection.IsProduct.assoc`: three sections.
* `Supermanifold.OddFamily.TwistSection.IsProduct.pull`: pullbacks of a product.
-/

open TopologicalSpace

noncomputable section

universe u

namespace SuperCommAlgebra

variable (A : SuperCommAlgebra.{u}) {d p q : ℕ}

theorem iterate_parity_of_parity {a : A} (h : A.parity a = (-1 : ℤ) ^ d • a) (m : ℕ) :
    A.parity^[m] a = (-1 : ℤ) ^ (m * d) • a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_zsmul, h, smul_smul, ← pow_add, Nat.succ_mul]

/-- The sign rule for the coefficients of two sections of the twist `T^m` that pass each other, in
frames with `k` and `l` lines. -/
theorem mul_iterate_parity_comm {k l m : ℕ} {a b : A} (ha : A.parity a = (-1 : ℤ) ^ (p + m * k) • a)
    (hb : A.parity b = (-1 : ℤ) ^ (q + m * l) • b) : a * A.parity^[m * k] b =
      (-1 : ℤ) ^ (p * q) • (-1 : ℤ) ^ (k * l * m) • (b * A.parity^[m * l] a) := by
  rw [A.iterate_parity_of_parity ha, A.iterate_parity_of_parity hb, mul_smul_comm, mul_smul_comm,
    A.mul_comm_of_parity ha hb]
  have e₁ : m * k * (q + m * l) + (p + m * k) * (q + m * l) =
      p * q + p * (m * l) + 2 * (m * k * (q + m * l)) := by ring
  have e₂ : p * q + k * l * m + m * l * (p + m * k) =
      p * q + p * (m * l) + m * (m + 1) * (k * l) := by ring
  rw [smul_smul, smul_smul, smul_smul, ← pow_add, ← pow_add, ← pow_add, e₁, e₂,
    pow_add _ _ (2 * _), pow_add _ _ (m * (m + 1) * _), (even_two_mul _).neg_one_pow,
    ((Nat.even_mul_succ_self m).mul_right _).neg_one_pow]

end SuperCommAlgebra

namespace Supermanifold.OddFamily

open Supermanifold.OddFamily.Frame (IsChange)

variable {S S' T : Supermanifold.{u}} {Y₁ Y₂ Y₃ Y₁₂ Y₂₃ Y : OddFamily S} {U : Opens S.space} {n : ℤ}
  {k k' k₁ k₂ k₃ : ℕ}

namespace TwistSection

theorem coeff_zsmul (s : Y.TwistSection n U) (m : ℤ) (φ : Y.Frame T k) (h : φ.IsOver U) :
    (m • s).coeff φ h = m • s.coeff φ h :=
  map_zsmul (AddMonoidHom.mk' (fun s : Y.TwistSection n U => s.coeff φ h) fun _ _ => rfl) m s

/-- The coefficients in two frames that differ by a permutation. -/
theorem coeff_of_perm (s : Y.TwistSection n U) {φ : Y.Frame T k} {φ' : Y.Frame T k'} (hk : k' = k)
    (σ : Fin k' ≃ Fin k) (hb : φ'.base = φ.base) (he : ∀ i, (φ'.map i).map = (φ.map (σ i)).map)
    (h : φ.IsOver U) (h' : φ'.IsOver U) : s.coeff φ' h' =
      ((Equiv.Perm.sign (σ.trans (finCongr hk.symm)) : ℤ) ^ n.natAbs) • s.coeff φ h := by
  subst hk
  have c : IsChange φ φ' (.id T) σ fun _ => 1 := ⟨hb, fun i => (he i).trans
    (congrArg (φ.map (σ i)).map.comp (oddLineMap_id T)).symm⟩
  rw [s.coeff_of_isChange c h h', Hom.onGlobal_id_apply, twistFactor, zsmul_eq_mul, Int.cast_pow]
  simp

theorem parity_coeff {s : Y.TwistSection n U} {p : ℕ} (hp : s.parity = (-1 : ℤ) ^ p • s)
    (φ : Y.Frame T k) (h : φ.IsOver U) : (T.functions ⊤).parity (s.coeff φ h) =
      (-1 : ℤ) ^ (p + n.natAbs * k) • s.coeff φ h := by
  have e : (-1) ^ (n.natAbs * k) * (T.functions ⊤).parity (s.coeff φ h) =
      (-1 : ℤ) ^ p • s.coeff φ h :=
    (congrArg (fun s => s.coeff φ h) hp).trans (coeff_zsmul s _ φ h)
  rw [add_comm, pow_add, mul_smul, ← e, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

section Comm

variable {i₁ : Isometry (.id S) Y₁ Y} {i₂ : Isometry (.id S) Y₂ Y} {s₁ : Y₁.TwistSection n U}
  {s₂ : Y₂.TwistSection n U} {s s' : Y.TwistSection n U} {p q : ℕ}

/-- **Commutativity**: the products of two homogeneous sections in either order differ by the sign
of their degrees. -/
theorem IsProduct.comm (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
    (hY₂ : IsProperMap Y₂.proj.toContinuousMap)
    (hi : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    (h : IsProduct i₁ i₂ s₁ s₂ s) (h' : IsProduct i₂ i₁ s₂ s₁ s')
    (hp : s₁.parity = (-1 : ℤ) ^ p • s₁) (hq : s₂.parity = (-1 : ℤ) ^ q • s₂) :
    s = (-1 : ℤ) ^ (p * q) • s' := by
  refine ext_of_union hY₁ hY₂ hi fun {T k₁ k₂} φ₁ φ₂ φ h₁ h₂ hφ e₁ e₂ => ?_
  have hi' : Function.Bijective (Sum.elim i₂.map.toContinuousMap i₁.map.toContinuousMap) := by
    rw [← Sum.elim_swap]
    exact hi.comp (Equiv.sumComm _ _).bijective
  obtain ⟨φ', e₂', e₁'⟩ := exists_union_frame hi' φ₂ φ₁ (e₂.1.symm.trans e₁.1)
  have hφ' : φ'.IsOver U := fun t _ => e₁'.1 ▸ h₁ (x := t) trivial
  let σ : Fin (k₁ + k₂) ≃ Fin (k₂ + k₁) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
  have hσ : Equiv.Perm.sign (σ.trans (finCongr (add_comm k₂ k₁))) = (-1) ^ (k₁ * k₂) :=
    sign_finSumFinEquiv_sumComm rfl (add_comm k₂ k₁) rfl
  rw [h φ₁ φ₂ φ h₁ h₂ hφ e₁ e₂, coeff_zsmul, s'.coeff_of_perm (add_comm k₁ k₂) σ
    (e₁.1.trans e₁'.1.symm) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) hφ' hφ, hσ,
    h' φ₂ φ₁ φ' h₂ h₁ hφ' e₂' e₁', SuperCommAlgebra.mul_iterate_parity_comm _
      (parity_coeff hp φ₁ h₁) (parity_coeff hq φ₂ h₂)]
  · simp [pow_mul]
  · refine (e₁.2 i).trans ((e₁'.2 i).symm.trans ?_)
    simp [σ]
  · refine (e₂.2 i).trans ((e₂'.2 i).symm.trans ?_)
    simp [σ]

end Comm

section Assoc

variable {i₁ : Isometry (.id S) Y₁ Y₁₂} {i₂ : Isometry (.id S) Y₂ Y₁₂} {j : Isometry (.id S) Y₁₂ Y}
  {j₃ : Isometry (.id S) Y₃ Y} {l₂ : Isometry (.id S) Y₂ Y₂₃} {l₃ : Isometry (.id S) Y₃ Y₂₃}
  {m₁ : Isometry (.id S) Y₁ Y} {m : Isometry (.id S) Y₂₃ Y} {s₁ : Y₁.TwistSection n U}
  {s₂ : Y₂.TwistSection n U} {s₃ : Y₃.TwistSection n U} {s₁₂ : Y₁₂.TwistSection n U}
  {s₂₃ : Y₂₃.TwistSection n U} {s s' : Y.TwistSection n U}

/-- **Associativity**: the product of three sections does not depend on the brackets. -/
theorem IsProduct.assoc (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
    (hY₂ : IsProperMap Y₂.proj.toContinuousMap) (hY₃ : IsProperMap Y₃.proj.toContinuousMap)
    (hi : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    (hj : Function.Bijective (Sum.elim j.map.toContinuousMap j₃.map.toContinuousMap))
    (hl : Function.Bijective (Sum.elim l₂.map.toContinuousMap l₃.map.toContinuousMap))
    (hm : Function.Bijective (Sum.elim m₁.map.toContinuousMap m.map.toContinuousMap))
    (e₁ : j.map.comp i₁.map = m₁.map) (e₂ : j.map.comp i₂.map = m.map.comp l₂.map)
    (e₃ : j₃.map = m.map.comp l₃.map) (h₁₂ : IsProduct i₁ i₂ s₁ s₂ s₁₂)
    (h : IsProduct j j₃ s₁₂ s₃ s) (h₂₃ : IsProduct l₂ l₃ s₂ s₃ s₂₃)
    (h' : IsProduct m₁ m s₁ s₂₃ s') : s = s' := by
  refine ext_of_frames fun x hx => ?_
  obtain ⟨V₁, hV₁, hx₁, k₁, φ₁, hφ₁⟩ := exists_frame_of_mem hY₁ hx
  obtain ⟨V₂, hV₂, hx₂, k₂, φ₂, hφ₂⟩ := exists_frame_of_mem hY₂ hx₁
  obtain ⟨V, hV, hxV, k₃, φ₃, hφ₃⟩ := exists_frame_of_mem hY₃ hx₂
  let ψ₁ := φ₁.comp (S.inclusion (hV.trans hV₂))
  let ψ₂ := φ₂.comp (S.inclusion hV)
  have hψ₁ : ψ₁.base = S.incl V :=
    (congrArg (Hom.comp · _) hφ₁).trans (incl_comp_inclusion _)
  have hψ₂ : ψ₂.base = S.incl V :=
    (congrArg (Hom.comp · _) hφ₂).trans (incl_comp_inclusion _)
  obtain ⟨φ₁₂, a₁, a₂⟩ := exists_union_frame hi ψ₁ ψ₂ (hψ₁.trans hψ₂.symm)
  obtain ⟨φ₂₃, b₂, b₃⟩ := exists_union_frame hl ψ₂ φ₃ (hψ₂.trans hφ₃.symm)
  obtain ⟨φ, c₁₂, c₃⟩ := exists_union_frame hj φ₁₂ φ₃ (a₁.1.trans (hψ₁.trans hφ₃.symm))
  obtain ⟨φ', d₁, d₂₃⟩ := exists_union_frame hm ψ₁ φ₂₃ (hψ₁.trans (b₃.1.trans hφ₃).symm)
  have hU {Z : OddFamily S} {k : ℕ} {χ : Z.Frame (S.sub V) k} (hχ : χ.base = S.incl V) :
      χ.IsOver U := fun t _ => hχ ▸ hV₁ (hV₂ (hV t.2))
  have hφ : φ.base = S.incl V := c₃.1.trans hφ₃
  have hφ' : φ'.base = S.incl V := d₁.1.trans hψ₁
  refine ⟨V, _, φ, hU hφ, hxV, hφ, ?_⟩
  have hi' : ∀ i, (φ.map i).map = (φ'.map (finCongr (add_assoc k₁ k₂ k₃) i)).map := by
    intro i
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
      · refine (c₁₂.2 _).trans ((congrArg j.map.comp (a₁.2 i)).trans (Eq.trans ?_ (d₁.2 i).symm))
        exact congrArg (Hom.comp · (ψ₁.map i).map) e₁
      · refine (c₁₂.2 _).trans ((congrArg j.map.comp (a₂.2 i)).trans (Eq.trans ?_
          ((d₂₃.2 _).trans (congrArg m.map.comp (b₂.2 i))).symm))
        exact congrArg (Hom.comp · (ψ₂.map i).map) e₂
    · have e : finCongr (add_assoc k₁ k₂ k₃) (finSumFinEquiv (.inr i)) =
        Fin.natAdd k₁ (Fin.natAdd k₂ i) := by
        ext
        exact add_assoc k₁ k₂ i
      rw [e]
      refine (c₃.2 i).trans (Eq.trans ?_ ((d₂₃.2 _).trans (congrArg m.map.comp (b₃.2 i))).symm)
      exact congrArg (Hom.comp · (φ₃.map i).map) e₃
  have e : (finCongr (add_assoc k₁ k₂ k₃)).trans (finCongr (add_assoc k₁ k₂ k₃).symm) =
    Equiv.refl _ := rfl
  rw [s'.coeff_of_perm (add_assoc k₁ k₂ k₃) _ (hφ.trans hφ'.symm) hi' (hU hφ') (hU hφ), e,
    Equiv.Perm.sign_refl, Units.val_one, one_pow, one_smul,
    h φ₁₂ φ₃ φ (hU (a₁.1.trans hψ₁)) (hU hφ₃) _ c₁₂ c₃,
    h₁₂ ψ₁ ψ₂ φ₁₂ (hU hψ₁) (hU hψ₂) _ a₁ a₂,
    h' ψ₁ φ₂₃ φ' (hU hψ₁) (hU (b₃.1.trans hφ₃)) _ d₁ d₂₃,
    h₂₃ ψ₂ φ₃ φ₂₃ (hU hψ₂) (hU hφ₃) _ b₂ b₃, iterate_map_mul, mul_assoc, mul_add,
    Function.iterate_add_apply]

end Assoc

section Pull

variable {f : Hom S' S} {Y₁' Y₂' Y' : OddFamily S'} {i₁' : Isometry (.id S') Y₁' Y'}
  {i₂' : Isometry (.id S') Y₂' Y'} {i₁ : Isometry (.id S) Y₁ Y} {i₂ : Isometry (.id S) Y₂ Y}
  {h₁ : Isometry f Y₁' Y₁} {h₂ : Isometry f Y₂' Y₂} {h : Isometry f Y' Y}
  {s₁ : Y₁.TwistSection n U} {s₂ : Y₂.TwistSection n U} {s : Y.TwistSection n U}

/-- **Naturality**: the pullback of a product is the product of the pullbacks. -/
theorem IsProduct.pull (hs : IsProduct i₁ i₂ s₁ s₂ s) (hh₁ : h₁.IsFibrewise)
    (hh₂ : h₂.IsFibrewise) (hh : h.IsFibrewise) (e₁ : h.map.comp i₁'.map = i₁.map.comp h₁.map)
    (e₂ : h.map.comp i₂'.map = i₂.map.comp h₂.map) :
    IsProduct i₁' i₂' (hh₁.pull s₁) (hh₂.pull s₂) (hh.pull s) :=
  fun φ₁ φ₂ φ hU₁ hU₂ hU a₁ a₂ => hs (hh₁.frame φ₁) (hh₂.frame φ₂) (hh.frame φ) hU₁ hU₂ hU
    ⟨(congrArg f.comp (a₁.1.trans (Hom.id_comp _))).trans (Hom.id_comp _).symm, fun i =>
      (congrArg h.map.comp (a₁.2 i)).trans (congrArg (Hom.comp · (φ₁.map i).map) e₁)⟩
    ⟨(congrArg f.comp (a₂.1.trans (Hom.id_comp _))).trans (Hom.id_comp _).symm, fun i =>
      (congrArg h.map.comp (a₂.2 i)).trans (congrArg (Hom.comp · (φ₂.map i).map) e₂)⟩

end Pull

/-- **The unit**: the product with the unit section on an empty family changes nothing. -/
theorem IsProduct.pull_one {Y₀ : OddFamily S} (h₀ : IsEmpty Y₀.total.space)
    {i₀ : Isometry (.id S) Y₀ Y} {i₁ h : Isometry (.id S) Y₁ Y}
    (hi : Function.Bijective (Sum.elim i₀.map.toContinuousMap i₁.map.toContinuousMap))
    (hh : h.IsFibrewise) (e : h.map = i₁.map) {s₁ : Y₁.TwistSection n U} {s : Y.TwistSection n U}
    (hs : IsProduct i₀ i₁ (.one n Y₀ h₀) s₁ s) : hh.pull s = s₁ :=
  ext fun {T k} φ hφ => by
    let φ₀ : Y₀.Frame T 0 := ⟨⟨φ.base, Fin.elim0⟩, fun _ y => (h₀.false y).elim⟩
    obtain ⟨ψ, a₀, a₁⟩ := exists_union_frame hi φ₀ φ rfl
    have hψ : ψ.IsOver U := fun t _ => a₁.1 ▸ hφ (x := t) trivial
    have hk : k = 0 + k := (zero_add k).symm
    have e' (i : Fin k) : finCongr hk i = Fin.natAdd 0 i := Fin.ext (zero_add _).symm
    have e'' : (finCongr hk).trans (finCongr hk.symm) = Equiv.refl _ := rfl
    refine (s.coeff_of_perm (φ := ψ) (φ' := hh.frame φ) hk (finCongr hk) a₁.1.symm (fun i => ?_) hψ
      hφ).trans ?_
    · rw [e', a₁.2]
      exact congrArg (Hom.comp · (φ.map i).map) e
    · rw [e'', Equiv.Perm.sign_refl, Units.val_one, one_pow, one_smul,
        hs φ₀ φ ψ hφ hφ hψ a₀ a₁]
      exact one_mul _

end TwistSection

section Sheaf

open TwistSection

variable (hY : IsProperMap Y.proj.toContinuousMap) (hY₁ : IsProperMap Y₁.proj.toContinuousMap)
  (hY₂ : IsProperMap Y₂.proj.toContinuousMap) (hY₃ : IsProperMap Y₃.proj.toContinuousMap)
  (hY₁₂ : IsProperMap Y₁₂.proj.toContinuousMap) (hY₂₃ : IsProperMap Y₂₃.proj.toContinuousMap)

theorem twistMul_comm {i₁ : Isometry (.id S) Y₁ Y} {i₂ : Isometry (.id S) Y₂ Y}
    (h : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    (h' : Function.Bijective (Sum.elim i₂.map.toContinuousMap i₁.map.toContinuousMap))
    {x : (Y₁.twistSheaf n hY₁).sections U} {y : (Y₂.twistSheaf n hY₂).sections U} {p q : ℕ}
    (hx : (Y₁.twistSheaf n hY₁).HasDegree x p) (hy : (Y₂.twistSheaf n hY₂).HasDegree y q) :
    (twistMul hY hY₁ hY₂ n i₁ i₂ h).app U x y =
      (-1 : ℤ) ^ (p * q) • (twistMul hY hY₂ hY₁ n i₂ i₁ h').app U y x :=
  (Y.twistEquiv n hY U).injective <| (map_zsmul (Y.twistEquiv n hY U) _ _).symm ▸
    IsProduct.comm hY₁ hY₂ h (isProduct_twistMul hY hY₁ hY₂ n h x y)
      (isProduct_twistMul hY hY₂ hY₁ n h' y x)
      (by rw [← twistEquiv_parity, hx, map_zsmul]) (by rw [← twistEquiv_parity, hy, map_zsmul])

theorem twistMul_assoc {i₁ : Isometry (.id S) Y₁ Y₁₂} {i₂ : Isometry (.id S) Y₂ Y₁₂}
    {j : Isometry (.id S) Y₁₂ Y} {j₃ : Isometry (.id S) Y₃ Y} {l₂ : Isometry (.id S) Y₂ Y₂₃}
    {l₃ : Isometry (.id S) Y₃ Y₂₃} {m₁ : Isometry (.id S) Y₁ Y} {m : Isometry (.id S) Y₂₃ Y}
    (hi : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    (hj : Function.Bijective (Sum.elim j.map.toContinuousMap j₃.map.toContinuousMap))
    (hl : Function.Bijective (Sum.elim l₂.map.toContinuousMap l₃.map.toContinuousMap))
    (hm : Function.Bijective (Sum.elim m₁.map.toContinuousMap m.map.toContinuousMap))
    (e₁ : j.map.comp i₁.map = m₁.map) (e₂ : j.map.comp i₂.map = m.map.comp l₂.map)
    (e₃ : j₃.map = m.map.comp l₃.map) (x y z) :
    (twistMul hY hY₁₂ hY₃ n j j₃ hj).app U ((twistMul hY₁₂ hY₁ hY₂ n i₁ i₂ hi).app U x y) z =
      (twistMul hY hY₁ hY₂₃ n m₁ m hm).app U x ((twistMul hY₂₃ hY₂ hY₃ n l₂ l₃ hl).app U y z) :=
  (Y.twistEquiv n hY U).injective <| IsProduct.assoc hY₁ hY₂ hY₃ hi hj hl hm e₁ e₂ e₃
    (isProduct_twistMul hY₁₂ hY₁ hY₂ n hi x y) (isProduct_twistMul hY hY₁₂ hY₃ n hj _ z)
    (isProduct_twistMul hY₂₃ hY₂ hY₃ n hl y z) (isProduct_twistMul hY hY₁ hY₂₃ n hm x _)

variable {f : Hom S' S} {Y₁' Y₂' Y' : OddFamily S'} (hY' : IsProperMap Y'.proj.toContinuousMap)
  (hY₁' : IsProperMap Y₁'.proj.toContinuousMap) (hY₂' : IsProperMap Y₂'.proj.toContinuousMap)

theorem twistMap_twistMul {i₁' : Isometry (.id S') Y₁' Y'} {i₂' : Isometry (.id S') Y₂' Y'}
    {i₁ : Isometry (.id S) Y₁ Y} {i₂ : Isometry (.id S) Y₂ Y} {h₁ : Isometry f Y₁' Y₁}
    {h₂ : Isometry f Y₂' Y₂} {h : Isometry f Y' Y}
    (hi' : Function.Bijective (Sum.elim i₁'.map.toContinuousMap i₂'.map.toContinuousMap))
    (hi : Function.Bijective (Sum.elim i₁.map.toContinuousMap i₂.map.toContinuousMap))
    (hh₁ : h₁.IsFibrewise) (hh₂ : h₂.IsFibrewise) (hh : h.IsFibrewise)
    (e₁ : h.map.comp i₁'.map = i₁.map.comp h₁.map) (e₂ : h.map.comp i₂'.map = i₂.map.comp h₂.map)
    (x y) : (h.twistMap hY' hY n hh).app U ((twistMul hY hY₁ hY₂ n i₁ i₂ hi).app U x y) =
      (twistMul hY' hY₁' hY₂' n i₁' i₂' hi').app _ ((h₁.twistMap hY₁' hY₁ n hh₁).app U x)
        ((h₂.twistMap hY₂' hY₂ n hh₂).app U y) := by
  refine (Y'.twistEquiv n hY' _).injective ((existsUnique_isProduct hY₁' hY₂' hi' _ _).unique ?_
    (isProduct_twistMul hY' hY₁' hY₂' n hi' _ _))
  rw [twistEquiv_twistMap', twistEquiv_twistMap', twistEquiv_twistMap']
  exact IsProduct.pull (isProduct_twistMul hY hY₁ hY₂ n hi x y) hh₁ hh₂ hh e₁ e₂

theorem twistMap_twistOne {h : Isometry f Y' Y} (hh : h.IsFibrewise) (e' : IsEmpty Y'.total.space)
    (e : IsEmpty Y.total.space) :
    (h.twistMap hY' hY n hh).app ⊤ (Y.twistOne n hY e) = Y'.twistOne n hY' e' := by
  refine (Y'.twistEquiv n hY' _).injective ((twistEquiv_twistMap' hY' hY hh _).trans ?_)
  exact TwistSection.ext fun φ _ => (coeff_twistOne hY n e (hh.frame φ)).trans
    (coeff_twistOne hY' n e' φ).symm

theorem twistMap_twistMul_twistOne {Y₀ : OddFamily S} (hY₀ : IsProperMap Y₀.proj.toContinuousMap)
    (h₀ : IsEmpty Y₀.total.space) {i₀ : Isometry (.id S) Y₀ Y} {i₁ h : Isometry (.id S) Y₁ Y}
    (hi : Function.Bijective (Sum.elim i₀.map.toContinuousMap i₁.map.toContinuousMap))
    (hh : h.IsFibrewise) (e : h.map = i₁.map) (x : (Y₁.twistSheaf n hY₁).sections U) :
    (h.twistMap hY₁ hY n hh).app U ((twistMul hY hY₀ hY₁ n i₀ i₁ hi).app U
      ((Y₀.twistSheaf n hY₀).restrict le_top (Y₀.twistOne n hY₀ h₀)) x) = x := by
  refine (Y₁.twistEquiv n hY₁ U).injective ((twistEquiv_twistMap' hY₁ hY hh _).trans
    (IsProduct.pull_one h₀ hi hh e ?_))
  have h₁ : Y₀.twistEquiv n hY₀ U ((Y₀.twistSheaf n hY₀).restrict le_top (Y₀.twistOne n hY₀ h₀)) =
      .one n Y₀ h₀ :=
    (twistEquiv_restrict hY₀ n le_top _).trans (congrArg (TwistSection.restrict le_top)
      ((Y₀.twistEquiv n hY₀ ⊤).apply_symm_apply _))
  intro T k₀ k₁ φ₀ φ₁ φ
  exact h₁ ▸ isProduct_twistMul hY hY₀ hY₁ n hi _ x φ₀ φ₁ φ

end Sheaf

end Supermanifold.OddFamily
