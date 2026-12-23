/-
Cyclic normal subgroups of Seifert groups over Euclidean bases with twisted translations.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreOrder
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldFacts
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Cyclic normal subgroups over Euclidean bases

The base groups of the sphere with four cone points of order two, of the projective plane with
two, of the Klein bottle and of the torus have cyclic normal subgroups, made of translations.
When the Euler number is not zero two independent translations lift to elements with commutator
a power of the fibre other than one, so no lift of a translation generates a normal subgroup, and
the cyclic normal subgroups of the Seifert group lie in the subgroup of the fibre.

Route: the translations are exhibited in the presentation; no geometry of the base is used.

## Main results

* `NormalSurfaces.SeifertClass.mem_zpowers_of_translations`: the group theory.
* `NormalSurfaces.SeifertClass.mem_zpowers_fibre_pillow`,
  `NormalSurfaces.SeifertClass.mem_zpowers_fibre_projective`,
  `NormalSurfaces.SeifertClass.mem_zpowers_fibre_klein`,
  `NormalSurfaces.SeifertClass.mem_zpowers_fibre_torus`: the four bases.
-/

namespace NormalSurfaces.SeifertClass

open Subgroup

section Translations

variable {G : Type*} [Group G] {h u v : G} {n : ℤ}

/-- Powers of two elements whose commutator is a central power. -/
theorem zpow_mul_zpow_of_conj (hu : Commute u h) (hv : Commute v h)
    (huv : u * v * u⁻¹ = v * h ^ n) (i j : ℤ) :
    u ^ i * v ^ j = v ^ j * u ^ i * h ^ (n * i * j) := by
  have h1 : ∀ j : ℤ, u * v ^ j * u⁻¹ = v ^ j * h ^ (n * j) := fun j => by
    rw [← conj_zpow, huv, (hv.zpow_right n).mul_zpow, ← zpow_mul]
  have h2 : SemiconjBy (v ^ j) (u * h ^ (n * j)) u := by
    show v ^ j * (u * h ^ (n * j)) = u * v ^ j
    rw [(hu.zpow_right (n * j)).eq, ← mul_assoc, ← h1 j, inv_mul_cancel_right]
  have h3 := h2.zpow_right i
  rw [(hu.zpow_right _).mul_zpow, ← zpow_mul, SemiconjBy] at h3
  rw [← h3, mul_assoc (v ^ j), show n * i * j = n * j * i by ring]

/-- The subgroup of two such translations and the centre is in normal form. -/
theorem exists_zpow_of_mem_closure (hu : Commute u h) (hv : Commute v h)
    (huv : u * v * u⁻¹ = v * h ^ n) {t : G} (ht : t ∈ closure {u, v, h}) :
    ∃ i j k : ℤ, t = u ^ i * v ^ j * h ^ k := by
  induction ht using closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | hx
    · exact ⟨1, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨0, 0, 1, by simp [Set.mem_singleton_iff.1 hx]⟩
  | one => exact ⟨0, 0, 0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, j, k, rfl⟩ := hx
    obtain ⟨i', j', k', rfl⟩ := hy
    refine ⟨i + i', j + j', -(n * i' * j) + k + k', ?_⟩
    have e := zpow_mul_zpow_of_conj hu hv huv i' j
    calc u ^ i * v ^ j * h ^ k * (u ^ i' * v ^ j' * h ^ k')
        = u ^ i * (v ^ j * u ^ i') * v ^ j' * h ^ k * h ^ k' := by
          simp only [mul_assoc]
          rw [← (hu.zpow_zpow i' k).left_comm, ← (hv.zpow_zpow j' k).left_comm]
      _ = u ^ i * (u ^ i' * v ^ j * h ^ (-(n * i' * j))) * v ^ j' * h ^ k * h ^ k' := by
          rw [e, zpow_neg, mul_inv_cancel_right]
      _ = _ := by
          simp only [zpow_add, mul_assoc]
          rw [← (hv.zpow_zpow j' _).left_comm]
  | inv x _ hx =>
    obtain ⟨i, j, k, rfl⟩ := hx
    refine ⟨-i, -j, -(n * i * j) - k, ?_⟩
    have e := zpow_mul_zpow_of_conj hu hv huv (-i) (-j)
    rw [e, show n * -i * -j = n * i * j by ring]
    simp only [mul_inv_rev, ← zpow_neg, mul_assoc, ← zpow_add]
    rw [(hv.zpow_zpow (-j) (-k)).symm.left_comm, (hu.zpow_zpow (-i) (-k)).symm.eq]
    ring_nf

/-- The commutator read the other way round. -/
theorem conj_symm (hu : Commute u h) (hv : Commute v h) (huv : u * v * u⁻¹ = v * h ^ n) :
    v * u * v⁻¹ = u * h ^ (-n) := by
  have e : u * v = v * u * h ^ n := by
    rw [mul_assoc v u, (hu.zpow_right n).eq, ← mul_assoc, ← huv, inv_mul_cancel_right]
  have e' : v * u = u * v * h ^ (-n) := by rw [e, zpow_neg, mul_inv_cancel_right]
  rw [e', mul_assoc (u * v), ← (hv.zpow_right (-n)).inv_left.eq, mul_assoc u,
    mul_inv_cancel_left]

/-- No power of a translation but the trivial one is a power of the centre. -/
theorem zpow_notMem_zpowers (hh : ¬ IsOfFinOrder h) (hn : n ≠ 0) (hu : Commute u h)
    (hv : Commute v h) (huv : u * v * u⁻¹ = v * h ^ n) {m : ℤ} (hm : m ≠ 0) :
    v ^ m ∉ zpowers h := fun hmem => by
  obtain ⟨l, e⟩ := mem_zpowers_iff.1 hmem
  have h1 : u * v ^ m * u⁻¹ = v ^ m * h ^ (n * m) := by
    rw [← conj_zpow, huv, (hv.zpow_right n).mul_zpow, ← zpow_mul]
  rw [← e, (hu.zpow_right l).eq, mul_inv_cancel_right] at h1
  exact hh (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, mul_ne_zero hn hm, left_eq_mul.1 h1⟩)

variable [(zpowers h).Normal]

/-- An element that inverts one translation modulo the centre generates no normal subgroup:
that translation would be torsion modulo the centre. -/
theorem false_of_normal_of_inverts (hh : ¬ IsOfFinOrder h) (hn : n ≠ 0) (hu : Commute u h)
    (hv : Commute v h) (huv : u * v * u⁻¹ = v * h ^ n) {t : G} (ht : (zpowers t).Normal)
    (hinv : ((t * v * t⁻¹ : G) : G ⧸ zpowers h) = ((v⁻¹ : G) : G ⧸ zpowers h)) : False := by
  obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (ht.conj_mem t (mem_zpowers t) v)
  set T : G ⧸ zpowers h := (t : G ⧸ zpowers h) with hT
  set V : G ⧸ zpowers h := (v : G ⧸ zpowers h) with hV
  have e1 : T * V * T⁻¹ = V⁻¹ := by simpa [hT, hV] using hinv
  have e2 : V * T * V⁻¹ = T ^ m := by
    rw [hT, hV, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← hm,
      QuotientGroup.mk_zpow]
  have e3 : V * V = T ^ (1 - m) := by
    have e : V * T = T * V⁻¹ := by
      calc V * T = (T * V * T⁻¹)⁻¹ * T := by rw [e1, inv_inv]
        _ = T * V⁻¹ := by group
    calc V * V = (V * T * V⁻¹)⁻¹ * (V * T * V⁻¹) * (V * V) := by group
      _ = (T ^ m)⁻¹ * (V * T * V) := by rw [← e2]; group
      _ = (T ^ m)⁻¹ * T := by rw [e]; group
      _ = T ^ (1 - m) := by group
  have e4 : V * V = (V * V)⁻¹ := by
    calc V * V = T * (V * V) * T⁻¹ := by rw [e3]; group
      _ = (V * V)⁻¹ := by
        rw [show T * (V * V) * T⁻¹ = (T * V * T⁻¹) * (T * V * T⁻¹) by group, e1, mul_inv_rev]
  refine zpow_notMem_zpowers hh hn hu hv huv (show (4 : ℤ) ≠ 0 by norm_num) ?_
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow, ← hV,
    show V ^ (4 : ℤ) = (V * V) * (V * V) by simp [zpow_ofNat, pow_succ, mul_assoc]]
  exact eq_inv_iff_mul_eq_one.1 e4

omit [(zpowers h).Normal] in
/-- A translation that generates a normal subgroup lies in the centre. -/
theorem mem_zpowers_of_mem_closure (hh : ¬ IsOfFinOrder h) (hn : n ≠ 0) (hu : Commute u h)
    (hv : Commute v h) (huv : u * v * u⁻¹ = v * h ^ n) {t : G} (ht : (zpowers t).Normal)
    (hA : t ∈ closure {u, v, h}) : t ∈ zpowers h := by
  obtain ⟨i, j, k, rfl⟩ := exists_zpow_of_mem_closure hu hv huv hA
  set t := u ^ i * v ^ j * h ^ k with hts
  have hth : Commute t h := (((hu.zpow_left i).mul_left (hv.zpow_left j)).mul_left
    (Commute.zpow_self h k))
  have hkey : ∀ (x : G) (c : ℤ), Commute x h → x * t * x⁻¹ = t * h ^ c → c = 0 := by
    intro x c hx e
    obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (ht.conj_mem t (mem_zpowers t) x)
    have e1 : t ^ (m - 1) = h ^ c := by
      rw [e] at hm
      rw [sub_eq_neg_add, zpow_add, hm, zpow_neg_one, inv_mul_cancel_left]
    have e2 : h ^ (c * (m - 1)) = 1 := by
      have e3 : x * t ^ (m - 1) * x⁻¹ = t ^ (m - 1) * h ^ (c * (m - 1)) := by
        rw [← conj_zpow, e, (hth.zpow_right c).mul_zpow, ← zpow_mul]
      rw [e1, (hx.zpow_right c).eq, mul_inv_cancel_right] at e3
      exact left_eq_mul.1 e3
    by_contra hc
    have hm1 : m = 1 := by
      by_contra hm'
      exact hh (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, mul_ne_zero hc (sub_ne_zero.2 hm'), e2⟩)
    rw [hm1, sub_self, zpow_zero] at e1
    exact hh (isOfFinOrder_iff_zpow_eq_one.2 ⟨c, hc, e1.symm⟩)
  have hj : j = 0 := by
    have := hkey u (n * j) hu (by
      rw [hts]
      calc u * (u ^ i * v ^ j * h ^ k) * u⁻¹
          = u ^ i * (u * v * u⁻¹) ^ j * (u * h ^ k * u⁻¹) := by rw [conj_zpow]; group
        _ = u ^ i * (v ^ j * h ^ (n * j)) * h ^ k := by
          rw [huv, (hv.zpow_right n).mul_zpow, ← zpow_mul, (hu.zpow_right k).eq,
            mul_inv_cancel_right]
        _ = _ := by group)
    exact (mul_eq_zero.1 this).resolve_left hn
  have hi : i = 0 := by
    have := hkey v (-n * i) hv (by
      rw [hts]
      calc v * (u ^ i * v ^ j * h ^ k) * v⁻¹
          = (v * u * v⁻¹) ^ i * v ^ j * (v * h ^ k * v⁻¹) := by rw [conj_zpow]; group
        _ = u ^ i * (h ^ (-n * i) * v ^ j) * h ^ k := by
          rw [conj_symm hu hv huv, (hu.zpow_right _).mul_zpow, ← zpow_mul, (hv.zpow_right k).eq,
            mul_inv_cancel_right, ← mul_assoc (u ^ i)]
        _ = _ := by rw [← (hv.zpow_zpow j _).eq]; group)
    exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 hn)
  exact mem_zpowers_iff.2 ⟨k, by simp [hts, hi, hj]⟩

/-- An element that inverts one of two translations modulo the centre. -/
def InvertsOne (h u v x : G) [(zpowers h).Normal] : Prop :=
  ((x * u * x⁻¹ : G) : G ⧸ zpowers h) = ((u⁻¹ : G) : G ⧸ zpowers h) ∨
    ((x * v * x⁻¹ : G) : G ⧸ zpowers h) = ((v⁻¹ : G) : G ⧸ zpowers h)

/-- **Two translations with a commutator in the centre.** If `x` and `y` normalise their
subgroup, generate the group with it, have their squares and that of their product in it, and
each of the three lies in it or inverts a translation modulo the centre, the cyclic normal
subgroups lie in the centre. -/
theorem mem_zpowers_of_translations (hh : ¬ IsOfFinOrder h) (hn : n ≠ 0) (hu : Commute u h)
    (hv : Commute v h) (huv : u * v * u⁻¹ = v * h ^ n) (x y : G)
    (hgen : closure ({u, v, h, x, y} : Set G) = ⊤)
    (hnorm : ∀ z ∈ ({x, y} : Set G), ∀ a ∈ ({u, v} : Set G), z * a * z⁻¹ ∈ closure {u, v, h})
    (hsq : x * x ∈ closure {u, v, h} ∧ y * y ∈ closure {u, v, h} ∧
      x * y * (x * y) ∈ closure {u, v, h})
    (hflip : ∀ z ∈ ({x, y, x * y} : Set G), z ∈ closure {u, v, h} ∨ InvertsOne h u v z)
    {t : G} (ht : (zpowers t).Normal) : t ∈ zpowers h := by
  set A := closure ({u, v, h} : Set G) with hA
  have hmem : ∀ a ∈ ({u, v, h} : Set G), a ∈ A := fun a ha => subset_closure ha
  have hAh : zpowers h ≤ A := zpowers_le.2 (hmem h (by simp))
  -- the subgroup is normal
  have hconj : ∀ z ∈ ({x, y} : Set G), ∀ a ∈ A, z * a * z⁻¹ ∈ A := fun z hz a ha => by
    induction ha using closure_induction with
    | mem a ha =>
      rcases ha with ha | ha | ha
      · exact hnorm z hz a (Or.inl ha)
      · exact hnorm z hz a (Or.inr ha)
      · rw [Set.mem_singleton_iff.1 ha]
        exact hAh ((inferInstance : (zpowers h).Normal).conj_mem h (mem_zpowers h) z)
    | one => simp
    | mul a b _ _ ha hb => simpa [mul_assoc] using mul_mem ha hb
    | inv a _ ha => simpa [mul_assoc] using inv_mem ha
  have hnormal : A.Normal := by
    have : ∀ z : G, z ∈ normalizer (A : Set G) := fun z => by
      have hz : z ∈ closure ({u, v, h, x, y} : Set G) := hgen ▸ mem_top z
      refine closure_le _ |>.2 ?_ hz
      have hle : (A : Set G) ⊆ normalizer (A : Set G) := le_normalizer
      have hxy : ∀ w ∈ ({x, y} : Set G), w * w ∈ A → w ∈ normalizer (A : Set G) := by
        intro w hw hw2
        rw [mem_normalizer_iff]
        refine fun a => ⟨fun ha => hconj w hw a ha, fun ha => ?_⟩
        have e := hconj w hw _ ha
        have : a = (w * w)⁻¹ * (w * (w * a * w⁻¹) * w⁻¹) * (w * w) := by group
        rw [this]
        exact mul_mem (mul_mem (inv_mem hw2) e) hw2
      rintro w (hw | hw | hw | hw | hw)
      · exact hle (hmem w (Or.inl hw))
      · exact hle (hmem w (Or.inr (Or.inl hw)))
      · exact hle (hmem w (Or.inr (Or.inr hw)))
      · exact hxy w (Or.inl hw) (by rw [hw]; exact hsq.1)
      · exact hxy w (Or.inr hw) (by rw [Set.mem_singleton_iff.1 hw]; exact hsq.2.1)
    exact ⟨fun a ha g => (mem_normalizer_iff.1 (this g) a).1 ha⟩
  -- the four cosets
  set X : G ⧸ A := (x : G ⧸ A) with hX
  set Y : G ⧸ A := (y : G ⧸ A) with hY
  have hXX : X * X = 1 := (QuotientGroup.eq_one_iff _).2 hsq.1
  have hYY : Y * Y = 1 := (QuotientGroup.eq_one_iff _).2 hsq.2.1
  have hXY : X * Y * (X * Y) = 1 := (QuotientGroup.eq_one_iff _).2 hsq.2.2
  have hcomm : Y * X = X * Y := by
    calc Y * X = X⁻¹ * (X * Y * (X * Y)) * Y⁻¹ := by group
      _ = X * Y := by
        rw [hXY, mul_one, inv_eq_of_mul_eq_one_right hXX, inv_eq_of_mul_eq_one_right hYY]
  have hcos : ∀ g : G, (g : G ⧸ A) = 1 ∨ ∃ z ∈ ({x, y, x * y} : Set G), (g : G ⧸ A) = z := by
    let S : Set (G ⧸ A) := {1, X, Y, X * Y}
    have hS : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S := by
      have hl : ∀ p : G ⧸ A, X * (X * p) = p := fun p => by rw [← mul_assoc, hXX, one_mul]
      have hm : ∀ p : G ⧸ A, Y * (Y * p) = p := fun p => by rw [← mul_assoc, hYY, one_mul]
      have hc : ∀ p : G ⧸ A, Y * (X * p) = X * (Y * p) := fun p => by
        rw [← mul_assoc, hcomm, mul_assoc]
      rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) <;>
        simp [S, mul_assoc, hl, hc, hcomm, hXX, hYY]
    have hinvS : ∀ p ∈ S, p⁻¹ = p := by
      rintro p (rfl | rfl | rfl | rfl)
      · simp
      · exact inv_eq_of_mul_eq_one_right hXX
      · exact inv_eq_of_mul_eq_one_right hYY
      · exact inv_eq_of_mul_eq_one_right hXY
    have hAS : ∀ g ∈ A, (g : G ⧸ A) ∈ S := fun g hg => Or.inl ((QuotientGroup.eq_one_iff g).2 hg)
    intro g
    have hg : (g : G ⧸ A) ∈ S := by
      have hg' : g ∈ closure ({u, v, h, x, y} : Set G) := hgen ▸ mem_top g
      induction hg' using closure_induction with
      | mem g hg =>
        rcases hg with hg | hg | hg | hg | hg
        · exact hAS g (hmem g (Or.inl hg))
        · exact hAS g (hmem g (Or.inr (Or.inl hg)))
        · exact hAS g (hmem g (Or.inr (Or.inr hg)))
        · simp [S, hg, hX]
        · simp [S, Set.mem_singleton_iff.1 hg, hY]
      | one => exact hAS 1 (one_mem _)
      | mul a b _ _ ha hb => rw [QuotientGroup.mk_mul]; exact hS _ ha _ hb
      | inv a _ ha => rw [QuotientGroup.mk_inv, hinvS _ ha]; exact ha
    rcases hg with e | e | e | e
    · exact Or.inl e
    · exact Or.inr ⟨x, by simp, e⟩
    · exact Or.inr ⟨y, by simp, e⟩
    · exact Or.inr ⟨x * y, by simp, by rw [e, hX, hY, QuotientGroup.mk_mul]⟩
  by_cases htA : t ∈ A
  · exact mem_zpowers_of_mem_closure hh hn hu hv huv ht htA
  exfalso
  rcases hcos t with e | ⟨z, hz, e⟩
  · exact htA ((QuotientGroup.eq_one_iff t).1 e)
  have hzA : z ∉ A := fun hzA => htA ((QuotientGroup.eq_one_iff t).1
    (e.trans ((QuotientGroup.eq_one_iff z).2 hzA)))
  -- the translations act trivially on each other modulo the centre
  have htriv : ∀ a ∈ A, ∀ w ∈ ({u, v} : Set G),
      ((a * w * a⁻¹ : G) : G ⧸ zpowers h) = (w : G ⧸ zpowers h) := by
    intro a ha w hw
    have hc : ∀ p ∈ ({u, v, h} : Set G), ∀ q ∈ ({u, v} : Set G),
        ((p * q * p⁻¹ : G) : G ⧸ zpowers h) = (q : G ⧸ zpowers h) := by
      have hpow : ∀ (q : G) (c : ℤ), ((q * h ^ c : G) : G ⧸ zpowers h) = (q : G ⧸ zpowers h) :=
        fun q c => QuotientGroup.mk_mul_of_mem q (zpow_mem (mem_zpowers h) c)
      rintro p (rfl | rfl | rfl) q (rfl | rfl)
      · simp
      · rw [huv, hpow]
      · rw [conj_symm hu hv huv, hpow]
      · simp
      · rw [← hu.eq, mul_inv_cancel_right]
      · rw [← hv.eq, mul_inv_cancel_right]
    induction ha using closure_induction with
    | mem a ha => exact hc a ha w hw
    | one => simp
    | mul a b _ _ ha hb =>
      rw [show a * b * w * (a * b)⁻¹ = a * (b * w * b⁻¹) * a⁻¹ by group, QuotientGroup.mk_mul,
        QuotientGroup.mk_mul, hb, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ha]
    | inv a _ ha =>
      calc ((a⁻¹ * w * a⁻¹⁻¹ : G) : G ⧸ zpowers h)
          = (a : G ⧸ zpowers h)⁻¹ * ((a * w * a⁻¹ : G) : G ⧸ zpowers h) * (a : G ⧸ zpowers h) := by
            rw [ha, inv_inv, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        _ = (w : G ⧸ zpowers h) := by
            rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
            congr 1
            group
  have hrest : z⁻¹ * t ∈ A := QuotientGroup.eq.1 e.symm
  have hconjt : ∀ w ∈ ({u, v} : Set G),
      ((t * w * t⁻¹ : G) : G ⧸ zpowers h) = ((z * w * z⁻¹ : G) : G ⧸ zpowers h) := fun w hw => by
    rw [show t * w * t⁻¹ = z * (z⁻¹ * t * w * (z⁻¹ * t)⁻¹) * z⁻¹ by group, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, htriv _ hrest w hw, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  rcases (hflip z hz).resolve_left hzA with e' | e'
  · exact false_of_normal_of_inverts hh (neg_ne_zero.2 hn) hv hu (conj_symm hu hv huv) ht
      ((hconjt u (by simp)).trans e')
  · exact false_of_normal_of_inverts hh hn hu hv huv ht ((hconjt v (by simp)).trans e')

end Translations

section Bases

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {b : ℤ}

/-- A generator of the base moves the fibre by its orientation character. -/
theorem of_mul_fibre_mul_inv (a : Gen ε g r) :
    (PresentedGroup.of (some a) : SeifertGroup ε g α β b) * PresentedGroup.of none *
        (PresentedGroup.of (some a))⁻¹ = PresentedGroup.of none ^ (baseSign a : ℤ) := by
  have h1 := PresentedGroup.one_of_mem (rels := seifertRels ε g α β b)
    (Or.inl (Set.mem_range_self a))
  simp only [map_mul, map_inv, map_zpow, fibreGen, zpow_neg] at h1
  exact mul_inv_eq_one.1 h1

/-- The relation of a cone generator. -/
theorem of_cone_pow (i : Fin r) :
    (PresentedGroup.of (some (cone i)) : SeifertGroup ε g α β b) ^ α i *
        PresentedGroup.of none ^ β i = 1 := by
  have h1 := PresentedGroup.one_of_mem (rels := seifertRels ε g α β b)
    (Or.inr (Set.mem_insert_of_mem _ (Set.mem_range_self i)))
  simpa [coneWord, liftWord, fibreGen, PresentedGroup.of] using h1

/-- The relation of the base. -/
theorem mk_baseWord :
    PresentedGroup.mk (seifertRels ε g α β b) (liftWord (baseWord ε g r)) *
        (PresentedGroup.of none : SeifertGroup ε g α β b) ^ (-b) = 1 := by
  have h1 := PresentedGroup.one_of_mem (rels := seifertRels ε g α β b)
    (Or.inr (Set.mem_insert _ _))
  simpa [fibreGen, PresentedGroup.of] using h1

/-- A set that holds the fibre and the generators of the base generates. -/
theorem closure_eq_top_of_gens {s : Set (SeifertGroup ε g α β b)}
    (hh : PresentedGroup.of none ∈ closure s)
    (hgen : ∀ a, PresentedGroup.of (some a) ∈ closure s) : closure s = ⊤ := by
  rw [eq_top_iff, ← PresentedGroup.closure_range_of, closure_le]
  rintro _ ⟨_ | a, rfl⟩
  exacts [hh, hgen a]

/-- **The sphere with four cones of order two**: normal cyclic subgroups lie in the fibre. -/
theorem mem_zpowers_fibre_pillow {b : ℤ} (hb : b + 2 ≠ 0)
    {t : SeifertGroup true 0 (fun _ : Fin 4 => 2) (fun _ => 1) b} (ht : (zpowers t).Normal) :
    t ∈ zpowers (PresentedGroup.of none) := by
  have hh : ¬ IsOfFinOrder
      (PresentedGroup.of none : SeifertGroup true 0 (fun _ : Fin 4 => 2) (fun _ => 1) b) := by
    have := infinite_orbifoldGroup (ε := true) (g := 0) (α := fun _ : Fin 4 => 2) (fun _ => le_rfl)
      nofun nofun fun _ _ => Or.inl le_rfl
    exact not_isOfFinOrder_fibre (fun _ => two_ne_zero)
      (orderOf_orbifold_cone (fun _ => le_rfl) nofun fun _ _ => by omega)
  have := normal_zpowers_fibre (ε := true) (g := 0) (α := fun _ : Fin 4 => 2) (β := fun _ => 1)
    (b := b)
  set h : SeifertGroup true 0 (fun _ : Fin 4 => 2) (fun _ => 1) b := PresentedGroup.of none
  let c : Fin 4 → SeifertGroup true 0 (fun _ : Fin 4 => 2) (fun _ => 1) b :=
    fun i => PresentedGroup.of (some (cone i))
  have hc : ∀ i, Commute (c i) h := fun i => by
    have e := of_mul_fibre_mul_inv (α := fun _ : Fin 4 => 2) (β := fun _ => 1) (b := b)
      (cone i : Gen true 0 4)
    simp only [baseSign, Units.val_one, zpow_one] at e
    exact mul_inv_eq_iff_eq_mul.1 e
  have hsq : ∀ i, c i * c i = h⁻¹ := fun i => by
    have e := of_cone_pow (ε := true) (g := 0) (α := fun _ : Fin 4 => 2) (β := fun _ => 1)
      (b := b) i
    simpa [pow_two] using eq_inv_of_mul_eq_one_left e
  have hinv : ∀ i, (c i)⁻¹ = c i * h := fun i => inv_eq_of_mul_eq_one_right (by
    rw [← mul_assoc, hsq, inv_mul_cancel])
  have hbase : c 0 * c 1 * c 2 * c 3 = h ^ b := by
    have e := mk_baseWord (ε := true) (g := 0) (α := fun _ : Fin 4 => 2) (β := fun _ => 1) (b := b)
    rw [zpow_neg, mul_inv_eq_one] at e
    rw [← e]
    simp [baseWord, surfaceWord, liftWord, List.finRange_succ, c, mul_assoc, PresentedGroup.of]
  obtain ⟨x, hx⟩ : ∃ x, x = c 1 := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ u, u = c 0 * x := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = x * c 2 := ⟨_, rfl⟩
  have hu : Commute u h := hu' ▸ hx ▸ (hc 0).mul_left (hc 1)
  have hv : Commute v h := hv' ▸ hx ▸ (hc 1).mul_left (hc 2)
  rw [← hx, ← hu'] at hbase
  have hxu : x * u * x⁻¹ = u⁻¹ * h ^ (-2 : ℤ) := by
    rw [hu', mul_inv_rev, hx, hinv 1, hinv 0]
    calc c 1 * (c 0 * c 1) * (c 1 * h) = c 1 * c 0 * (c 1 * c 1) * h := by group
      _ = c 1 * c 0 := by rw [hsq]; group
      _ = c 1 * (h * c 0) * h * h ^ (-2 : ℤ) := by rw [← (hc 0).eq]; group
      _ = _ := by group
  have hxv : x * v * x⁻¹ = v⁻¹ * h ^ (-2 : ℤ) := by
    rw [hv', mul_inv_rev, hx, hinv 1, hinv 2]
    calc c 1 * (c 1 * c 2) * (c 1 * h) = (c 1 * c 1) * (c 2 * c 1) * h := by group
      _ = h⁻¹ * ((c 2 * c 1) * h) := by rw [hsq]; group
      _ = c 2 * c 1 := by rw [((hc 2).mul_left (hc 1)).eq, inv_mul_cancel_left]
      _ = c 2 * (h * c 1) * h * h ^ (-2 : ℤ) := by rw [← (hc 1).eq]; group
      _ = _ := by group
  have hc2 : c 2 = x * v * h := by
    rw [hv', hx, ← mul_assoc, hsq, mul_assoc, (hc 2).eq, inv_mul_cancel_left]
  have huv : u * v * u⁻¹ = v * h ^ (-(2 * b + 4)) := by
    -- the square of the fourth cone
    have hw : Commute (u * c 2) (h ^ b) := (hu.mul_left (hc 2)).zpow_right b
    have h3 : u * c 2 * (u * c 2) = h ^ (2 * b + 1) := by
      have e := hsq 3
      rw [show c 3 = (u * c 2)⁻¹ * h ^ b by rw [eq_inv_mul_iff_mul_eq, ← hbase],
        hw.inv_left.symm.mul_mul_mul_comm, ← mul_inv_rev, ← eq_mul_inv_iff_mul_eq,
        inv_eq_iff_eq_inv] at e
      rw [e]
      group
    have hux : Commute (u * x * v) h := (hu.mul_left (hx ▸ hc 1)).mul_left hv
    have h4 : u * v⁻¹ * u⁻¹ * v * h ^ (-3 : ℤ) = h ^ (2 * b + 1) := calc
      u * v⁻¹ * u⁻¹ * v * h ^ (-3 : ℤ)
          = u * v⁻¹ * u⁻¹ * (v * h ^ (-5 : ℤ)) * h ^ (2 : ℤ) := by group
      _ = u * v⁻¹ * (u⁻¹ * h ^ (-2 : ℤ)) * (h ^ (-2 : ℤ) * h⁻¹ * v) * h ^ (2 : ℤ) := by
          rw [(hv.zpow_right _).eq]; group
      _ = u * (v⁻¹ * h ^ (-2 : ℤ)) * (u⁻¹ * h ^ (-2 : ℤ)) * h⁻¹ * v * h ^ (2 : ℤ) := by
          conv_lhs => rw [(hu.inv_left.zpow_right _).eq]
          group
      _ = u * (x * v * x⁻¹) * (x * u * x⁻¹) * (x * x) * v * h ^ (2 : ℤ) := by
          rw [hxv, hxu, hx, hsq]
      _ = u * x * v * (u * x * v * h) * h := by rw [zpow_two]; group
      _ = u * x * v * (h * (u * x * v)) * h := by rw [hux.eq]
      _ = u * (x * v * h) * (u * (x * v * h)) := by group
      _ = h ^ (2 * b + 1) := by rw [← hc2, h3]
    have h5 : u * v⁻¹ * u⁻¹ = v⁻¹ * h ^ (2 * b + 4) := calc
      u * v⁻¹ * u⁻¹ = u * v⁻¹ * u⁻¹ * v * h ^ (-3 : ℤ) * h ^ (3 : ℤ) * v⁻¹ := by group
      _ = h ^ (2 * b + 4) * v⁻¹ := by rw [h4]; group
      _ = v⁻¹ * h ^ (2 * b + 4) := (hv.inv_left.zpow_right _).eq.symm
    rw [← conj_inv, inv_eq_iff_eq_inv, mul_inv_rev] at h5
    rw [h5, inv_inv, ← zpow_neg, (hv.zpow_right _).eq]
  have hnn : -(2 * b + 4) ≠ 0 := by omega
  have hmem : ∀ a ∈ ({u, v, h} : Set _), a ∈ closure ({u, v, h} : Set _) :=
    fun a ha => subset_closure ha
  have hA : ∀ w ∈ closure ({u, v, h} : Set _), ∀ k : ℤ, w * h ^ k ∈ closure ({u, v, h} : Set _) :=
    fun w hw k => mul_mem hw (zpow_mem (hmem h (by simp)) k)
  have hinvert : InvertsOne h u v x := Or.inl (by
    rw [hxu, QuotientGroup.mk_mul_of_mem _ (zpow_mem (mem_zpowers h) _)])
  refine mem_zpowers_of_translations hh hnn hu hv huv x 1 ?_ ?_ ?_ ?_ ht
  · refine closure_eq_top_of_gens (subset_closure (by simp [h])) fun a => ?_
    have hk : ∀ {k : SeifertGroup true 0 (fun _ : Fin 4 => 2) (fun _ => 1) b},
        k ∈ ({u, v, h, x, 1} : Set _) → k ∈ closure ({u, v, h, x, 1} : Set _) :=
      fun hk => subset_closure hk
    rcases a with i | ⟨j, -⟩
    · show c i ∈ _
      have h0 : c 0 ∈ closure ({u, v, h, x, 1} : Set _) := by
        rw [show c 0 = u * x⁻¹ by rw [hu', mul_inv_cancel_right]]
        exact mul_mem (hk (by simp)) (inv_mem (hk (by simp)))
      have h2 : c 2 ∈ closure ({u, v, h, x, 1} : Set _) := by
        rw [hc2]
        exact mul_mem (mul_mem (hk (by simp)) (hk (by simp))) (hk (by simp))
      fin_cases i
      · exact h0
      · exact hk (by simp [hx])
      · exact h2
      · show c 3 ∈ _
        rw [show c 3 = (c 0 * c 1 * c 2)⁻¹ * h ^ b by rw [← hbase, hu', hx, inv_mul_cancel_left]]
        exact mul_mem (inv_mem (mul_mem (mul_mem h0 (hk (by simp [hx]))) h2))
          (zpow_mem (hk (by simp)) _)
    · exact j.elim0
  · rintro z (rfl | rfl) a (rfl | rfl)
    · rw [hxu]; exact hA _ (inv_mem (hmem _ (by simp))) _
    · rw [hxv]; exact hA _ (inv_mem (hmem _ (by simp))) _
    · simpa using hmem _ (by simp)
    · simpa using hmem _ (by simp)
  · have : x * x ∈ closure ({u, v, h} : Set _) := by
      rw [hx, hsq]; exact inv_mem (hmem _ (by simp))
    exact ⟨this, by simp, by simpa using this⟩
  · rintro z (rfl | rfl | rfl)
    · exact Or.inr hinvert
    · exact Or.inl (one_mem _)
    · exact Or.inr (by simpa using hinvert)

/-- **The projective plane with two cones of order two**: normal cyclic subgroups lie in the
fibre. -/
theorem mem_zpowers_fibre_projective {b : ℤ} (hb : b + 1 ≠ 0)
    {t : SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) b} (ht : (zpowers t).Normal) :
    t ∈ zpowers (PresentedGroup.of none) := by
  have hh : ¬ IsOfFinOrder
      (PresentedGroup.of none : SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) b) := by
    have := infinite_orbifoldGroup (ε := false) (g := 1) (α := fun _ : Fin 2 => 2)
      (fun _ => le_rfl) (fun _ => one_ne_zero) (fun _ _ => le_rfl) nofun
    exact not_isOfFinOrder_fibre (fun _ => two_ne_zero)
      (orderOf_orbifold_cone (fun _ => le_rfl) (fun _ => one_ne_zero) nofun)
  have := normal_zpowers_fibre (ε := false) (g := 1) (α := fun _ : Fin 2 => 2) (β := fun _ => 1)
    (b := b)
  set h : SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) b := PresentedGroup.of none
  let c : Fin 2 → SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) b :=
    fun i => PresentedGroup.of (some (cone i))
  set a : SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) b :=
    PresentedGroup.of (some (Sum.inr ((0 : Fin 1), ())))
  have hc : ∀ i, Commute (c i) h := fun i => by
    have e := of_mul_fibre_mul_inv (α := fun _ : Fin 2 => 2) (β := fun _ => 1) (b := b)
      (cone i : Gen false 1 2)
    simp only [baseSign, Units.val_one, zpow_one] at e
    exact mul_inv_eq_iff_eq_mul.1 e
  have ha : ∀ k : ℤ, a * h ^ k * a⁻¹ = h ^ (-k) := fun k => by
    have e := of_mul_fibre_mul_inv (α := fun _ : Fin 2 => 2) (β := fun _ => 1) (b := b)
      (Sum.inr ((0 : Fin 1), ()) : Gen false 1 2)
    rw [← conj_zpow, e, ← zpow_mul]
    simp [baseSign, h]
  have hsq : ∀ i, c i * c i = h⁻¹ := fun i => by
    have e := of_cone_pow (ε := false) (g := 1) (α := fun _ : Fin 2 => 2) (β := fun _ => 1)
      (b := b) i
    simpa [pow_two] using eq_inv_of_mul_eq_one_left e
  have hbase : c 0 * c 1 * (a * a) = h ^ b := by
    have e := mk_baseWord (ε := false) (g := 1) (α := fun _ : Fin 2 => 2) (β := fun _ => 1) (b := b)
    rw [zpow_neg, mul_inv_eq_one] at e
    rw [← e]
    simp [baseWord, surfaceWord, liftWord, List.finRange_succ, c, a, mul_assoc, pow_two,
      PresentedGroup.of]
  obtain ⟨v, hv'⟩ : ∃ v, v = a * a := ⟨_, rfl⟩
  obtain ⟨g, hg'⟩ : ∃ g, g = c 0 * a := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ u, u = g * g := ⟨_, rfl⟩
  rw [← hv'] at hbase
  have hgh : ∀ k : ℤ, g * h ^ k * g⁻¹ = h ^ (-k) := fun k => by
    calc g * h ^ k * g⁻¹ = c 0 * (a * h ^ k * a⁻¹) * (c 0)⁻¹ := by rw [hg']; group
      _ = h ^ (-k) := by rw [ha, ((hc 0).zpow_right _).eq, mul_inv_cancel_right]
  have hflip2 : ∀ w, (∀ k : ℤ, w * h ^ k * w⁻¹ = h ^ (-k)) → Commute (w * w) h := fun w hw => by
    refine mul_inv_eq_iff_eq_mul.1 ?_
    calc w * w * h * (w * w)⁻¹ = w * (w * h ^ (1 : ℤ) * w⁻¹) * w⁻¹ := by group
      _ = h := by rw [hw, hw, neg_neg, zpow_one]
  have hu : Commute u h := hu' ▸ hflip2 g hgh
  have hv : Commute v h := hv' ▸ hflip2 a ha
  -- the second cone through the first
  have hc1 : c 1 = c 0 * v⁻¹ * h ^ (b + 1) := by
    calc c 1 = (c 0)⁻¹ * (c 0 * c 1 * v) * v⁻¹ := by group
      _ = (c 0)⁻¹ * (h ^ b * v⁻¹) := by rw [hbase, mul_assoc]
      _ = c 0 * (h * h ^ b) * v⁻¹ := by
          rw [inv_eq_of_mul_eq_one_right (b := c 0 * h) (by
            rw [← mul_assoc, hsq, inv_mul_cancel])]
          group
      _ = c 0 * v⁻¹ * h ^ (b + 1) := by
          rw [← zpow_one_add, add_comm 1 b, mul_assoc, ← (hv.inv_left.zpow_right _).eq, mul_assoc]
  have hc0v : c 0 * v * (c 0)⁻¹ = v⁻¹ * h ^ (2 * (b + 1)) := by
    have e1 : c 0 * v⁻¹ * (c 0 * v⁻¹) * h ^ (2 * (b + 1)) = h⁻¹ := by
      have hcom : Commute (c 0 * v⁻¹) (h ^ (b + 1)) :=
        ((hc 0).mul_left hv.inv_left).zpow_right _
      rw [← hsq 1, hc1, hcom.symm.mul_mul_mul_comm, ← zpow_add, two_mul]
    have e2 : c 0 * v⁻¹ * (c 0)⁻¹ * v * (h ^ (2 * (b + 1)) * v⁻¹ * v⁻¹) = 1 := by
      calc c 0 * v⁻¹ * (c 0)⁻¹ * v * (h ^ (2 * (b + 1)) * v⁻¹ * v⁻¹)
          = c 0 * v⁻¹ * (c 0)⁻¹ * (v * h ^ (2 * (b + 1))) * v⁻¹ * v⁻¹ := by group
        _ = c 0 * v⁻¹ * (c 0)⁻¹ * h ^ (2 * (b + 1)) * v⁻¹ := by
            rw [(hv.zpow_right _).eq]; group
        _ = c 0 * v⁻¹ * (c 0 * h) * h ^ (2 * (b + 1)) * v⁻¹ := by
            rw [inv_eq_of_mul_eq_one_right (a := c 0) (b := c 0 * h) (by
              rw [← mul_assoc, hsq, inv_mul_cancel])]
        _ = c 0 * v⁻¹ * c 0 * (h * h ^ (2 * (b + 1))) * v⁻¹ := by group
        _ = c 0 * v⁻¹ * c 0 * (v⁻¹ * (h * h ^ (2 * (b + 1)))) := by
            rw [(hv.inv_left.mul_right (hv.inv_left.zpow_right _)).eq]; group
        _ = c 0 * v⁻¹ * (c 0 * v⁻¹) * (h ^ (2 * (b + 1)) * h) := by
            rw [(Commute.self_zpow h _).eq]; group
        _ = 1 := by rw [← mul_assoc, e1, inv_mul_cancel]
    have e3 : c 0 * v⁻¹ * (c 0)⁻¹ = h ^ (-(2 * (b + 1))) * v := by
      calc c 0 * v⁻¹ * (c 0)⁻¹ = c 0 * v⁻¹ * (c 0)⁻¹ * v * (h ^ (2 * (b + 1)) * v⁻¹ * v⁻¹) *
            (v * v * h ^ (-(2 * (b + 1))) * v⁻¹) := by group
        _ = _ := by
            rw [e2, one_mul, mul_assoc v v, ((hv.zpow_right (-(2 * (b + 1)))).eq)]
            calc v * (h ^ (-(2 * (b + 1))) * v) * v⁻¹ = v * h ^ (-(2 * (b + 1))) := by group
              _ = _ := (hv.zpow_right _).eq
    rw [← conj_inv] at e3
    rw [← inv_inv (c 0 * v * (c 0)⁻¹), e3, mul_inv_rev, ← zpow_neg, neg_neg]
  have hgv : g * v * g⁻¹ = v⁻¹ * h ^ (2 * (b + 1)) := by
    rw [← hc0v, hg', hv']; group
  have hgv' : g⁻¹ * v * g = v⁻¹ * h ^ (-(2 * (b + 1))) := by
    have e : g⁻¹ * v⁻¹ * g = v * h ^ (2 * (b + 1)) := calc
      g⁻¹ * v⁻¹ * g = g⁻¹ * (v⁻¹ * h ^ (2 * (b + 1))) * g *
          (g⁻¹ * (g * h ^ (2 * (b + 1)) * g⁻¹) * g) := by rw [hgh]; group
      _ = v * h ^ (2 * (b + 1)) := by rw [← hgv]; group
    calc g⁻¹ * v * g = (g⁻¹ * v⁻¹ * g)⁻¹ := by group
      _ = v⁻¹ * h ^ (-(2 * (b + 1))) := by
        rw [e, mul_inv_rev, ← zpow_neg, ← (hv.inv_left.zpow_right _).eq]
  have huv : u * v * u⁻¹ = v * h ^ (-(4 * (b + 1))) := by
    calc u * v * u⁻¹ = g * (g * v * g⁻¹) * g⁻¹ := by rw [hu']; group
      _ = g * (v⁻¹ * h ^ (2 * (b + 1))) * g⁻¹ := by rw [hgv]
      _ = (g * v * g⁻¹)⁻¹ * (g * h ^ (2 * (b + 1)) * g⁻¹) := by group
      _ = v * h ^ (-(2 * (b + 1))) * h ^ (-(2 * (b + 1))) := by
          rw [hgv, hgh, mul_inv_rev, inv_inv, ← zpow_neg, (hv.zpow_right _).eq]
      _ = _ := by group
  have hinvc : (c 0)⁻¹ = c 0 * h :=
    inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, hsq, inv_mul_cancel])
  have hca : a * c 0 = v * g⁻¹ * h⁻¹ := by
    rw [hv', hg', mul_inv_rev, hinvc]
    group
  have hau : a * u * a⁻¹ = u⁻¹ * h ^ (-(2 * (b + 1))) := by
    calc a * u * a⁻¹ = a * c 0 * (a * c 0) := by rw [hu', hg']; group
      _ = v * (g⁻¹ * h⁻¹ * g) * (g⁻¹ * v * g) * (g⁻¹ * g⁻¹) * h⁻¹ := by rw [hca]; group
      _ = v * h * (v⁻¹ * h ^ (-(2 * (b + 1)))) * u⁻¹ * h⁻¹ := by
          rw [hgv', hu', mul_inv_rev, show g⁻¹ * h⁻¹ * g = h by
            calc g⁻¹ * h⁻¹ * g = g⁻¹ * (g * h ^ (1 : ℤ) * g⁻¹) * g := by rw [hgh, zpow_neg_one]
              _ = h := by group]
      _ = v * (h * v⁻¹) * h ^ (-(2 * (b + 1))) * u⁻¹ * h⁻¹ := by group
      _ = h ^ (-(2 * (b + 1)) + 1) * u⁻¹ * h⁻¹ := by rw [← hv.inv_left.eq]; group
      _ = u⁻¹ * h ^ (-(2 * (b + 1))) := by
          rw [← (hu.inv_left.zpow_right _).eq]; group
  have hc0u : c 0 * u * (c 0)⁻¹ = u⁻¹ * h ^ (-(2 * (b + 1))) := by
    calc c 0 * u * (c 0)⁻¹ = (c 0 * c 0) * (a * u * a⁻¹) * (c 0 * c 0)⁻¹ := by
          rw [hu', hg']; group
      _ = h⁻¹ * (u⁻¹ * h ^ (-(2 * (b + 1)))) * h := by rw [hau, hsq, inv_inv]
      _ = _ := by rw [← mul_assoc, ← (hu.inv_left.inv_right).eq]; group
  have hnn : -(4 * (b + 1)) ≠ 0 := by omega
  have hmem : ∀ w ∈ ({u, v, h} : Set _), w ∈ closure ({u, v, h} : Set _) :=
    fun w hw => subset_closure hw
  have hA : ∀ w ∈ closure ({u, v, h} : Set _), ∀ k : ℤ, w * h ^ k ∈ closure ({u, v, h} : Set _) :=
    fun w hw k => mul_mem hw (zpow_mem (hmem h (by simp)) k)
  refine mem_zpowers_of_translations hh hnn hu hv huv (c 0) a ?_ ?_ ?_ ?_ ht
  · have hk : ∀ {k : SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) b},
        k ∈ ({u, v, h, c 0, a} : Set _) → k ∈ closure ({u, v, h, c 0, a} : Set _) :=
      fun hk => subset_closure hk
    refine closure_eq_top_of_gens (hk (by simp [h])) fun w => ?_
    rcases w with i | ⟨j, ⟨⟩⟩
    · fin_cases i
      · exact hk (by simp [c])
      · show c 1 ∈ _
        rw [hc1]
        exact mul_mem (mul_mem (hk (by simp)) (inv_mem (hk (by simp))))
          (zpow_mem (hk (by simp)) _)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact hk (by simp [a])
  · rintro z (rfl | rfl) w (hw | hw) <;> rw [hw]
    · rw [hc0u]; exact hA _ (inv_mem (hmem _ (by simp))) _
    · rw [hc0v]; exact hA _ (inv_mem (hmem _ (by simp))) _
    · rw [hau]; exact hA _ (inv_mem (hmem _ (by simp))) _
    · rw [show a * v * a⁻¹ = v by rw [hv']; group]; exact hmem _ (by simp)
  · refine ⟨?_, ?_, ?_⟩
    · rw [hsq]; exact inv_mem (hmem _ (by simp))
    · rw [← hv']; exact hmem _ (by simp)
    · rw [← hg', ← hu']; exact hmem _ (by simp)
  · have hq : ∀ (w : SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) b) (k : ℤ),
        ((w * h ^ k : SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) b) :
          SeifertGroup false 1 (fun _ : Fin 2 => 2) (fun _ => 1) b ⧸ zpowers h) = w :=
      fun w k => QuotientGroup.mk_mul_of_mem w (zpow_mem (mem_zpowers h) k)
    rintro z (rfl | rfl | rfl)
    · exact Or.inr (Or.inr (by rw [hc0v, hq]))
    · exact Or.inr (Or.inl (by rw [hau, hq]))
    · rw [← hg']
      exact Or.inr (Or.inr (by rw [hgv, hq]))

/-- **The Klein bottle**: normal cyclic subgroups lie in the fibre. -/
theorem mem_zpowers_fibre_klein {α : Fin 0 → ℕ} {β : Fin 0 → ℤ} {b : ℤ} (hb : b ≠ 0)
    {t : SeifertGroup false 2 α β b} (ht : (zpowers t).Normal) :
    t ∈ zpowers (PresentedGroup.of none) := by
  have hh : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup false 2 α β b) := by
    have := infinite_orbifoldGroup (ε := false) (g := 2) (α := α) (fun i => i.elim0)
      (fun _ => two_ne_zero) (fun _ h => by omega) nofun
    exact not_isOfFinOrder_fibre (fun i => i.elim0) (fun i => i.elim0)
  have := normal_zpowers_fibre (ε := false) (g := 2) (α := α) (β := β) (b := b)
  set h : SeifertGroup false 2 α β b := PresentedGroup.of none
  let a : Fin 2 → SeifertGroup false 2 α β b :=
    fun i => PresentedGroup.of (some (Sum.inr (i, ())))
  have ha : ∀ i, ∀ k : ℤ, a i * h ^ k * (a i)⁻¹ = h ^ (-k) := fun i k => by
    have e := of_mul_fibre_mul_inv (α := α) (β := β) (b := b) (Sum.inr (i, ()) : Gen false 2 0)
    rw [← conj_zpow, e, ← zpow_mul]
    simp [baseSign, h]
  have hbase : a 0 * a 0 * (a 1 * a 1) = h ^ b := by
    have e := mk_baseWord (ε := false) (g := 2) (α := α) (β := β) (b := b)
    rw [zpow_neg, mul_inv_eq_one] at e
    rw [← e]
    simp [baseWord, surfaceWord, liftWord, List.finRange_succ, a, mul_assoc, pow_two,
      PresentedGroup.of]
  obtain ⟨v, hv'⟩ : ∃ v, v = a 0 * a 0 := ⟨_, rfl⟩
  obtain ⟨u, hu'⟩ : ∃ u, u = a 0 * a 1 := ⟨_, rfl⟩
  have hmove : ∀ i j (k : ℤ), a i * a j * h ^ k * (a i * a j)⁻¹ = h ^ k := fun i j k => by
    calc a i * a j * h ^ k * (a i * a j)⁻¹ = a i * (a j * h ^ k * (a j)⁻¹) * (a i)⁻¹ := by group
      _ = h ^ k := by rw [ha, ha, neg_neg]
  have hu : Commute u h := hu' ▸ mul_inv_eq_iff_eq_mul.1 (by simpa using hmove 0 1 1)
  have hv : Commute v h := hv' ▸ mul_inv_eq_iff_eq_mul.1 (by simpa using hmove 0 0 1)
  have hsq1 : a 1 * a 1 = v⁻¹ * h ^ b := by
    rw [← hbase, hv', inv_mul_cancel_left]
  have hxu : a 0 * u * (a 0)⁻¹ = u⁻¹ * h ^ b := by
    calc a 0 * u * (a 0)⁻¹ = a 0 * a 0 * (a 1 * a 1) * u⁻¹ := by rw [hu']; group
      _ = _ := by rw [hbase, ← (hu.inv_left.zpow_right b).eq]
  have huv : u * v * u⁻¹ = v * h ^ (2 * b) := by
    calc u * v * u⁻¹
        = a 0 * (a 1 * (h ^ b * (a 1 * a 1)⁻¹) * (a 1)⁻¹) * (a 0)⁻¹ := by
          rw [← hbase, hu', hv']; group
      _ = a 0 * ((a 1 * h ^ b * (a 1)⁻¹) * (a 1 * a 1)⁻¹) * (a 0)⁻¹ := by group
      _ = a 0 * (h ^ (-b) * (h ^ (-b) * v)) * (a 0)⁻¹ := by
          rw [ha, hsq1, mul_inv_rev, inv_inv, ← zpow_neg]
      _ = (a 0 * h ^ (-b) * (a 0)⁻¹) * (a 0 * h ^ (-b) * (a 0)⁻¹) * (a 0 * v * (a 0)⁻¹) := by
          group
      _ = h ^ (2 * b) * v := by
          rw [ha, neg_neg, ← zpow_add, two_mul, hv']; group
      _ = v * h ^ (2 * b) := (hv.zpow_right _).eq.symm
  have hmem : ∀ w ∈ ({u, v, h} : Set _), w ∈ closure ({u, v, h} : Set _) :=
    fun w hw => subset_closure hw
  refine mem_zpowers_of_translations hh (mul_ne_zero two_ne_zero hb) hu hv huv (a 0) 1
    ?_ ?_ ?_ ?_ ht
  · have hk : ∀ {k : SeifertGroup false 2 α β b},
        k ∈ ({u, v, h, a 0, 1} : Set _) → k ∈ closure ({u, v, h, a 0, 1} : Set _) :=
      fun hk => subset_closure hk
    refine closure_eq_top_of_gens (hk (by simp [h])) fun w => ?_
    rcases w with i | ⟨j, ⟨⟩⟩
    · exact i.elim0
    · fin_cases j
      · exact hk (by simp [a])
      · show a 1 ∈ _
        rw [show a 1 = (a 0)⁻¹ * u by rw [hu', inv_mul_cancel_left]]
        exact mul_mem (inv_mem (hk (by simp))) (hk (by simp))
  · rintro z (rfl | rfl) w (hw | hw) <;> rw [hw]
    · rw [hxu]; exact mul_mem (inv_mem (hmem _ (by simp))) (zpow_mem (hmem h (by simp)) _)
    · rw [show a 0 * v * (a 0)⁻¹ = v by rw [hv']; group]; exact hmem _ (by simp)
    · simpa using hmem _ (by simp)
    · simpa using hmem _ (by simp)
  · refine ⟨hv' ▸ hmem _ (by simp), by simp, ?_⟩
    rw [mul_one]
    exact hv' ▸ hmem _ (by simp)
  · have hflip : InvertsOne h u v (a 0) := Or.inl (by
      rw [hxu, QuotientGroup.mk_mul_of_mem _ (zpow_mem (mem_zpowers h) _)])
    rintro z (rfl | rfl | rfl)
    · exact Or.inr hflip
    · exact Or.inl (one_mem _)
    · exact Or.inr (by simpa using hflip)

/-- **The torus**: normal cyclic subgroups lie in the fibre. -/
theorem mem_zpowers_fibre_torus {α : Fin 0 → ℕ} {β : Fin 0 → ℤ} {b : ℤ} (hb : b ≠ 0)
    {t : SeifertGroup true 1 α β b} (ht : (zpowers t).Normal) :
    t ∈ zpowers (PresentedGroup.of none) := by
  have hh : ¬ IsOfFinOrder (PresentedGroup.of none : SeifertGroup true 1 α β b) := by
    have := infinite_orbifoldGroup (ε := true) (g := 1) (α := α) (fun i => i.elim0) nofun nofun
      (fun _ h => by omega)
    exact not_isOfFinOrder_fibre (fun i => i.elim0) (fun i => i.elim0)
  have := normal_zpowers_fibre (ε := true) (g := 1) (α := α) (β := β) (b := b)
  set h : SeifertGroup true 1 α β b := PresentedGroup.of none
  let a : Bool → SeifertGroup true 1 α β b :=
    fun i => PresentedGroup.of (some (Sum.inr ((0 : Fin 1), i)))
  have ha : ∀ i, Commute (a i) h := fun i => by
    have e := of_mul_fibre_mul_inv (α := α) (β := β) (b := b)
      (Sum.inr ((0 : Fin 1), i) : Gen true 1 0)
    simp only [baseSign, cond_true, Units.val_one, zpow_one] at e
    exact mul_inv_eq_iff_eq_mul.1 e
  have huv : a false * a true * (a false)⁻¹ = a true * h ^ b := by
    have e := mk_baseWord (ε := true) (g := 1) (α := α) (β := β) (b := b)
    rw [zpow_neg, mul_inv_eq_one] at e
    rw [((ha true).zpow_right b).eq, ← e]
    simp [baseWord, surfaceWord, liftWord, List.finRange_succ, a, mul_assoc, PresentedGroup.of]
  refine mem_zpowers_of_translations hh hb (ha false) (ha true) huv 1 1 ?_ ?_ (by simp) ?_ ht
  · refine closure_eq_top_of_gens (subset_closure (by simp [h])) fun w => ?_
    rcases w with i | ⟨j, i⟩
    · exact i.elim0
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      cases i <;> exact subset_closure (by simp [a])
  · rintro z (rfl | rfl) w (rfl | rfl) <;> exact Subgroup.subset_closure (by simp)
  · intro z hz
    exact Or.inl (by rcases hz with rfl | rfl | rfl <;> simp)

end Bases

end NormalSurfaces.SeifertClass
