import Canon.CategoryTheory.Linear.QuasiIsomorphism


namespace Given_0ba54afe

namespace GivenExample

end GivenExample


namespace GivenExample
namespace Sol

@[ext]
structure K : Type where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ

namespace K

def equivProd : K ≃ ℤ × ℤ × ℤ × ℤ where
  toFun f := (f.c0, f.c1, f.c2, f.c3)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup K := equivProd.addCommGroup

instance : One K := ⟨⟨1, 0, 0, 0⟩⟩

instance : Mul K := ⟨fun f g => ⟨f.c0 * g.c0, f.c0 * g.c1 + f.c1 * g.c0, f.c0 * g.c2 + f.c2 * g.c0,
    f.c0 * g.c3 + f.c3 * g.c0 + f.c1 * g.c2 - f.c2 * g.c1⟩⟩

@[simp] theorem zero_c0 : (0 : K).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : K).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : K).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : K).c3 = 0 := rfl
@[simp] theorem one_c0 : (1 : K).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : K).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : K).c2 = 0 := rfl
@[simp] theorem one_c3 : (1 : K).c3 = 0 := rfl
@[simp] theorem add_c0 (f g : K) : (f + g).c0 = f.c0 + g.c0 := rfl
@[simp] theorem add_c1 (f g : K) : (f + g).c1 = f.c1 + g.c1 := rfl
@[simp] theorem add_c2 (f g : K) : (f + g).c2 = f.c2 + g.c2 := rfl
@[simp] theorem add_c3 (f g : K) : (f + g).c3 = f.c3 + g.c3 := rfl
@[simp] theorem neg_c0 (f : K) : (-f).c0 = -f.c0 := rfl
@[simp] theorem neg_c1 (f : K) : (-f).c1 = -f.c1 := rfl
@[simp] theorem neg_c2 (f : K) : (-f).c2 = -f.c2 := rfl
@[simp] theorem neg_c3 (f : K) : (-f).c3 = -f.c3 := rfl
@[simp] theorem sub_c0 (f g : K) : (f - g).c0 = f.c0 - g.c0 := rfl
@[simp] theorem sub_c1 (f g : K) : (f - g).c1 = f.c1 - g.c1 := rfl
@[simp] theorem sub_c2 (f g : K) : (f - g).c2 = f.c2 - g.c2 := rfl
@[simp] theorem sub_c3 (f g : K) : (f - g).c3 = f.c3 - g.c3 := rfl
@[simp] theorem mul_c0 (f g : K) : (f * g).c0 = f.c0 * g.c0 := rfl
@[simp] theorem mul_c1 (f g : K) : (f * g).c1 = f.c0 * g.c1 + f.c1 * g.c0 := rfl
@[simp] theorem mul_c2 (f g : K) : (f * g).c2 = f.c0 * g.c2 + f.c2 * g.c0 := rfl
@[simp] theorem mul_c3 (f g : K) :
    (f * g).c3 = f.c0 * g.c3 + f.c3 * g.c0 + f.c1 * g.c2 - f.c2 * g.c1 := rfl
@[simp] theorem zsmul_c0 (n : ℤ) (f : K) : (n • f).c0 = n * f.c0 := rfl
@[simp] theorem zsmul_c1 (n : ℤ) (f : K) : (n • f).c1 = n * f.c1 := rfl
@[simp] theorem zsmul_c2 (n : ℤ) (f : K) : (n • f).c2 = n * f.c2 := rfl
@[simp] theorem zsmul_c3 (n : ℤ) (f : K) : (n • f).c3 = n * f.c3 := rfl
@[simp] theorem usmul_c0 (u : ℤˣ) (f : K) : (u • f).c0 = (u : ℤ) * f.c0 := rfl
@[simp] theorem usmul_c1 (u : ℤˣ) (f : K) : (u • f).c1 = (u : ℤ) * f.c1 := rfl
@[simp] theorem usmul_c2 (u : ℤˣ) (f : K) : (u • f).c2 = (u : ℤ) * f.c2 := rfl
@[simp] theorem usmul_c3 (u : ℤˣ) (f : K) : (u • f).c3 = (u : ℤ) * f.c3 := rfl

theorem mul_assoc' (f g h : K) : f * g * h = f * (g * h) := by
  ext <;> simp <;> ring

theorem one_mul' (f : K) : 1 * f = f := by
  ext <;> simp

theorem mul_one' (f : K) : f * 1 = f := by
  ext <;> simp

theorem add_mul' (f g h : K) : (f + g) * h = f * h + g * h := by
  ext <;> simp <;> ring

theorem mul_add' (f g h : K) : f * (g + h) = f * g + f * h := by
  ext <;> simp <;> ring

theorem smul_mul' (n : ℤ) (f g : K) : (n • f) * g = n • (f * g) := by
  ext <;> simp <;> ring

theorem mul_smul' (n : ℤ) (f g : K) : f * (n • g) = n • (f * g) := by
  ext <;> simp <;> ring

def mulL : K →ₗ[ℤ] K →ₗ[ℤ] K :=
  LinearMap.mk₂ ℤ (fun f g => f * g) add_mul' smul_mul' mul_add' mul_smul'

def dHom : K →+ K where
  toFun f := ⟨2 * f.c1, 0, 2 * f.c3, 0⟩
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp <;> ring

def d : K →ₗ[ℤ] K := dHom.toIntLinearMap

@[simp] theorem d_c0 (f : K) : (d f).c0 = 2 * f.c1 := rfl
@[simp] theorem d_c1 (f : K) : (d f).c1 = 0 := rfl
@[simp] theorem d_c2 (f : K) : (d f).c2 = 2 * f.c3 := rfl
@[simp] theorem d_c3 (f : K) : (d f).c3 = 0 := rfl

theorem d_d (f : K) : d (d f) = 0 := by
  ext <;> simp

theorem d_one : d 1 = 0 := by
  ext <;> simp

def deg (n : ℤ) : Submodule ℤ K where
  carrier := {f | (n ≠ 0 → f.c0 = 0) ∧ (n ≠ 1 → f.c1 = 0) ∧ (n ≠ 1 → f.c2 = 0) ∧ (n ≠ 2 → f.c3 = 0)}
  add_mem' := by
    rintro f g ⟨hf0, hf1, hf2, hf3⟩ ⟨hg0, hg1, hg2, hg3⟩
    exact ⟨fun h => by simp [hf0 h, hg0 h], fun h => by simp [hf1 h, hg1 h],
      fun h => by simp [hf2 h, hg2 h], fun h => by simp [hf3 h, hg3 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro n f ⟨hf0, hf1, hf2, hf3⟩
    exact ⟨fun h => by simp [hf0 h], fun h => by simp [hf1 h],
      fun h => by simp [hf2 h], fun h => by simp [hf3 h]⟩

theorem one_mem : (1 : K) ∈ deg 0 :=
  ⟨fun h => absurd rfl h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem d_mem {n : ℤ} {f : K} (hf : f ∈ deg n) : d f ∈ deg (n - 1) := by
  obtain ⟨-, hf1, -, hf3⟩ := hf
  refine ⟨fun h => ?_, fun _ => rfl, fun h => ?_, fun _ => rfl⟩
  · have h1 : n ≠ 1 := fun h' => h (by rw [h']; rfl)
    simp [hf1 h1]
  · have h2 : n ≠ 2 := fun h' => h (by rw [h']; rfl)
    simp [hf3 h2]

theorem mul_zero_aux {p q i j a b : ℤ} (ha : p ≠ i → a = 0) (hb : q ≠ j → b = 0)
    (h : p + q ≠ i + j) : a * b = 0 := by
  by_cases hp : p = i
  · by_cases hq : q = j
    · exact absurd (by rw [hp, hq]) h
    · rw [hb hq, mul_zero]
  · rw [ha hp, zero_mul]

theorem mul_mem {p q : ℤ} {f g : K} (hf : f ∈ deg p) (hg : g ∈ deg q) : f * g ∈ deg (p + q) := by
  obtain ⟨hf0, hf1, hf2, hf3⟩ := hf
  obtain ⟨hg0, hg1, hg2, hg3⟩ := hg
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [mul_c0]
    exact mul_zero_aux hf0 hg0 (by simpa using h)
  · rw [mul_c1, mul_zero_aux hf0 hg1 (by simpa using h), mul_zero_aux hf1 hg0 (by simpa using h),
      add_zero]
  · rw [mul_c2, mul_zero_aux hf0 hg2 (by simpa using h), mul_zero_aux hf2 hg0 (by simpa using h),
      add_zero]
  · rw [mul_c3, mul_zero_aux hf0 hg3 (by simpa using h), mul_zero_aux hf3 hg0 (by simpa using h),
      mul_zero_aux hf1 hg2 (by simpa using h), mul_zero_aux hf2 hg1 (by simpa using h)]
    simp

theorem parity_of_mem {p : ℤ} {f : K} (hf : f ∈ deg p) :
    (Even p ∧ f.c1 = 0 ∧ f.c2 = 0) ∨ (Odd p ∧ f.c0 = 0 ∧ f.c3 = 0) := by
  obtain ⟨hf0, hf1, hf2, hf3⟩ := hf
  rcases Int.even_or_odd p with hp | hp
  · have h1 : p ≠ 1 := by
      rintro rfl
      exact absurd hp (by decide)
    exact Or.inl ⟨hp, hf1 h1, hf2 h1⟩
  · have h0 : p ≠ 0 := by
      rintro rfl
      exact absurd hp (by decide)
    have h2 : p ≠ 2 := by
      rintro rfl
      exact absurd hp (by decide)
    exact Or.inr ⟨hp, hf0 h0, hf3 h2⟩

theorem leibniz {q : ℤ} (f : K) {g : K} (hg : g ∈ deg q) :
    d (g * f) = d g * f + q.negOnePow • (g * d f) := by
  rcases parity_of_mem hg with ⟨hq, h1, h2⟩ | ⟨hq, h0, h3⟩
  · rw [Int.negOnePow_even q hq]
    ext
    all_goals simp [h1, h2]
    all_goals ring
  · rw [Int.negOnePow_odd q hq]
    ext
    all_goals simp [h0, h3]
    all_goals ring

theorem mul_comm' {p q : ℤ} {f g : K} (hf : f ∈ deg p) (hg : g ∈ deg q) :
    f * g = (p * q).negOnePow • (g * f) := by
  rcases parity_of_mem hf with ⟨hp, hf1, hf2⟩ | ⟨hp, hf0, hf3⟩
  · rw [Int.negOnePow_even _ (hp.mul_right q)]
    ext
    all_goals simp [hf1, hf2]
    all_goals ring
  · rcases parity_of_mem hg with ⟨hq, hg1, hg2⟩ | ⟨hq, hg0, hg3⟩
    · rw [Int.negOnePow_even _ (hq.mul_left p)]
      ext
      all_goals simp [hf0, hf3, hg1, hg2]
      all_goals ring
    · rw [Int.negOnePow_odd _ (hp.mul hq)]
      ext
      all_goals simp [hf0, hf3, hg0, hg3]
      all_goals ring

theorem interchange {p q : ℤ} {f : K} (f' g : K) {g' : K} (hf : f ∈ deg p) (hg' : g' ∈ deg q) :
    (f' * g') * (f * g) = (p * q).negOnePow • ((f' * f) * (g' * g)) := by
  rcases parity_of_mem hf with ⟨hp, hf1, hf2⟩ | ⟨hp, hf0, hf3⟩
  · rw [Int.negOnePow_even _ (hp.mul_right q)]
    ext
    all_goals simp [hf1, hf2]
    all_goals ring
  · rcases parity_of_mem hg' with ⟨hq, hg1, hg2⟩ | ⟨hq, hg0, hg3⟩
    · rw [Int.negOnePow_even _ (hq.mul_left p)]
      ext
      all_goals simp [hf0, hf3, hg1, hg2]
      all_goals ring
    · rw [Int.negOnePow_odd _ (hp.mul hq)]
      ext
      all_goals simp [hf0, hf3, hg0, hg3]
      all_goals ring

def proj (n : ℤ) : K →+ deg n where
  toFun f := ⟨⟨if n = 0 then f.c0 else 0, if n = 1 then f.c1 else 0, if n = 1 then f.c2 else 0,
      if n = 2 then f.c3 else 0⟩,
    fun h => if_neg h, fun h => if_neg h, fun h => if_neg h, fun h => if_neg h⟩
  map_zero' := by
    apply Subtype.ext
    ext <;> simp
  map_add' f g := by
    apply Subtype.ext
    ext
    all_goals simp only [Submodule.coe_add, add_c0, add_c1, add_c2, add_c3]
    all_goals split_ifs
    all_goals simp

theorem proj_self {n : ℤ} (f : deg n) : proj n (f : K) = f := by
  obtain ⟨f, hf0, hf1, hf2, hf3⟩ := f
  apply Subtype.ext
  ext
  · show (if n = 0 then f.c0 else 0) = f.c0
    split_ifs with h
    · rfl
    · exact (hf0 h).symm
  · show (if n = 1 then f.c1 else 0) = f.c1
    split_ifs with h
    · rfl
    · exact (hf1 h).symm
  · show (if n = 1 then f.c2 else 0) = f.c2
    split_ifs with h
    · rfl
    · exact (hf2 h).symm
  · show (if n = 2 then f.c3 else 0) = f.c3
    split_ifs with h
    · rfl
    · exact (hf3 h).symm

theorem proj_of_ne {n m : ℤ} (h : m ≠ n) (f : deg n) : proj m (f : K) = 0 := by
  obtain ⟨f, hf0, hf1, hf2, hf3⟩ := f
  apply Subtype.ext
  ext
  · show (if m = 0 then f.c0 else 0) = 0
    split_ifs with h'
    · exact hf0 (fun h'' => h (h'.trans h''.symm))
    · rfl
  · show (if m = 1 then f.c1 else 0) = 0
    split_ifs with h'
    · exact hf1 (fun h'' => h (h'.trans h''.symm))
    · rfl
  · show (if m = 1 then f.c2 else 0) = 0
    split_ifs with h'
    · exact hf2 (fun h'' => h (h'.trans h''.symm))
    · rfl
  · show (if m = 2 then f.c3 else 0) = 0
    split_ifs with h'
    · exact hf3 (fun h'' => h (h'.trans h''.symm))
    · rfl

theorem eq_zero_of_mem {n : ℤ} {f : K} (hf : f ∈ deg n) (h0 : n ≠ 0) (h1 : n ≠ 1) (h2 : n ≠ 2) :
    f = 0 :=
  K.ext (hf.1 h0) (hf.2.1 h1) (hf.2.2.1 h1) (hf.2.2.2 h2)

theorem proj_sum (f : K) :
    ((proj 0 f : K) + (proj 1 f : K) + (proj 2 f : K)) = f := by
  ext
  · show (if (0 : ℤ) = 0 then f.c0 else 0) + (if (1 : ℤ) = 0 then f.c0 else 0) +
      (if (2 : ℤ) = 0 then f.c0 else 0) = f.c0
    simp
  · show (if (0 : ℤ) = 1 then f.c1 else 0) + (if (1 : ℤ) = 1 then f.c1 else 0) +
      (if (2 : ℤ) = 1 then f.c1 else 0) = f.c1
    simp
  · show (if (0 : ℤ) = 1 then f.c2 else 0) + (if (1 : ℤ) = 1 then f.c2 else 0) +
      (if (2 : ℤ) = 1 then f.c2 else 0) = f.c2
    simp
  · show (if (0 : ℤ) = 2 then f.c3 else 0) + (if (1 : ℤ) = 2 then f.c3 else 0) +
      (if (2 : ℤ) = 2 then f.c3 else 0) = f.c3
    simp

def decomp : K →+ DirectSum ℤ fun n => deg n :=
  (DirectSum.of (fun n => deg n) 0).comp (proj 0) + (DirectSum.of (fun n => deg n) 1).comp (proj 1) +
    (DirectSum.of (fun n => deg n) 2).comp (proj 2)

theorem decomp_apply (f : K) : decomp f =
    DirectSum.of (fun n => deg n) 0 (proj 0 f) + DirectSum.of (fun n => deg n) 1 (proj 1 f) +
      DirectSum.of (fun n => deg n) 2 (proj 2 f) := rfl

theorem decomp_coe (n : ℤ) (f : deg n) : decomp (f : K) = DirectSum.of (fun n => deg n) n f := by
  rw [decomp_apply]
  by_cases h0 : n = 0
  · subst h0
    rw [proj_self, proj_of_ne (by decide), proj_of_ne (by decide), map_zero, map_zero, add_zero,
      add_zero]
  · by_cases h1 : n = 1
    · subst h1
      rw [proj_self, proj_of_ne (by decide), proj_of_ne (by decide), map_zero, map_zero, zero_add,
        add_zero]
    · by_cases h2 : n = 2
      · subst h2
        rw [proj_self, proj_of_ne (by decide), proj_of_ne (by decide), map_zero, map_zero,
          zero_add, zero_add]
      · rw [proj_of_ne (Ne.symm h0), proj_of_ne (Ne.symm h1), proj_of_ne (Ne.symm h2), map_zero,
          map_zero, map_zero, add_zero, add_zero]
        have hf : f = 0 := Subtype.ext (eq_zero_of_mem f.2 h0 h1 h2)
        rw [hf, map_zero]

instance decomposition : DirectSum.Decomposition deg :=
  DirectSum.Decomposition.ofAddHom deg decomp
    (by
      ext f : 1
      show DirectSum.coeAddMonoidHom deg (decomp f) = f
      rw [decomp_apply, map_add, map_add, DirectSum.coeAddMonoidHom_of,
        DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
      exact proj_sum f)
    (by
      refine DirectSum.addHom_ext fun n f => ?_
      show decomp (DirectSum.coeAddMonoidHom deg (DirectSum.of (fun n => deg n) n f)) =
        DirectSum.of (fun n => deg n) n f
      rw [DirectSum.coeAddMonoidHom_of]
      exact decomp_coe n f)

def x : K := ⟨0, 1, 0, 0⟩

def three : K := ⟨3, 0, 0, 0⟩

theorem x_mem : x ∈ deg 1 :=
  ⟨fun _ => rfl, fun h => absurd rfl h, fun h => absurd rfl h, fun _ => rfl⟩

theorem three_mem : three ∈ deg 0 :=
  ⟨fun h => absurd rfl h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem d_three : d three = 0 := by
  ext <;> simp [three]

theorem d_x : d x = 1 * three - 1 := by
  ext <;> simp [x, three]

theorem d_x' : d x = three * 1 - 1 := by
  ext <;> simp [x, three]

theorem three_comm (f : K) : three * f = f * three := by
  ext <;> simp [three] <;> ring

theorem three_not_invertible (g : K) : g * three ≠ 1 := by
  intro h
  have h0 : g.c0 * 3 = 1 := congrArg K.c0 h
  omega

theorem assoc_nat (f g h : K) : 1 * ((f * g) * h) = (f * (g * h)) * 1 := by
  rw [one_mul', mul_one', mul_assoc']

theorem braid_nat {p q : ℤ} {f g : K} (hf : f ∈ deg p) (hg : g ∈ deg q) :
    1 * (f * g) = (p * q).negOnePow • ((g * f) * 1) := by
  rw [one_mul', mul_one']
  exact mul_comm' hf hg

theorem pentagon_aux : ((1 : K) * 1) * (1 * (1 * 1)) = (1 : K) * 1 := by
  simp only [one_mul']

theorem hexagon_aux : (1 : K) * (1 * 1) = ((1 : K) * 1) * (1 * (1 * 1)) := by
  simp only [one_mul']

theorem mu_nat (f g : K) : three * (f * g) = (f * g) * three :=
  three_comm (f * g)

theorem mu_assoc : ((1 : K) * three) * (three * 1) = (three * ((1 : K) * three)) * 1 := by
  simp only [one_mul', mul_one']

theorem mu_symm : three * 1 = 1 * three := by
  rw [one_mul', mul_one']

end K

open CategoryTheory

inductive Obj : Type
  | a : Obj
  | b : Obj

instance : Nontrivial Obj := ⟨⟨Obj.a, Obj.b, fun h => Obj.noConfusion h⟩⟩

instance : Category.{0, 0} Obj where
  Hom _ _ := K
  id _ := (1 : K)
  comp f g := (g * f : K)
  id_comp f := K.mul_one' f
  comp_id f := K.one_mul' f
  assoc f g h := (K.mul_assoc' h g f).symm

instance : Preadditive Obj where
  homGroup _ _ := inferInstanceAs (AddCommGroup K)
  add_comp _ _ _ f f' g := K.mul_add' g f f'
  comp_add _ _ _ f g g' := K.add_mul' g g' f

instance : ChainDGCategory ℤ Obj where
  homDeg _ _ := K.deg
  decomposition _ _ := K.decomposition
  d _ _ := K.d
  d_mem := fun h => K.d_mem h
  d_d := fun f => K.d_d f
  id_mem := fun _ => K.one_mem
  comp_mem := fun {_ _ _ p q _ _} hf hg => (add_comm q p) ▸ K.mul_mem hg hf
  d_comp := fun f _ hg => K.leibniz f hg

theorem closedDegZero_one (X Y : Obj) :
    ChainDGCategory.closedDegZero Obj (X := X) (Y := Y) (1 : K) :=
  ⟨K.one_mem, K.d_one⟩

theorem closedDegZero_three (X Y : Obj) :
    ChainDGCategory.closedDegZero Obj (X := X) (Y := Y) K.three :=
  ⟨K.three_mem, K.d_three⟩

def isoOne (X Y : Obj) : X ≅ Y where
  hom := (1 : K)
  inv := (1 : K)
  hom_inv_id := K.one_mul' 1
  inv_hom_id := K.one_mul' 1

instance : DGSymmetricMonoidalCategory ℤ Obj where
  tensorObj X _ := X
  tensorHom := K.mulL
  tensorHom_mem := fun hf hg => K.mul_mem hf hg
  d_tensorHom := fun g hf => K.leibniz g hf
  tensorHom_id := fun _ _ => K.one_mul' 1
  tensorHom_comp := fun f' g _ hf hg' => K.interchange f' g hf hg'
  associator _ _ _ := isoOne _ _
  associator_mem := fun _ _ _ => closedDegZero_one _ _
  associator_naturality := fun f g h => K.assoc_nat f g h
  braiding _ _ := isoOne _ _
  braiding_mem := fun _ _ => closedDegZero_one _ _
  braiding_naturality := fun hf hg => K.braid_nat hf hg
  pentagon := fun _ _ _ _ => K.pentagon_aux
  hexagon := fun _ _ _ => K.hexagon_aux
  symmetry := fun _ _ => K.one_mul' 1

def F : DGSymmetricMonoidalFunctor ℤ Obj Obj where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mem := fun h => h
  map_d := fun _ => rfl
  μ _ _ := K.three
  μ_mem := fun _ _ => closedDegZero_three _ _
  μ_natural := fun f g => K.mu_nat f g
  associativity := fun _ _ _ => K.mu_assoc
  symmetry := fun _ _ => K.mu_symm

theorem F_μ_not_isIso (X Y : Obj) : ¬ IsIso (F.μ X Y) := by
  rintro ⟨g, hg, -⟩
  exact K.three_not_invertible g hg

theorem isIso_three (X Y : ChainDGCategory.ZeroCycleCategory Obj) :
    IsIso ((Quotient.functor (ChainDGCategory.zeroBoundaryRel Obj)).map
      (⟨K.three, closedDegZero_three X.obj Y.obj⟩ : X ⟶ Y)) :=
  ⟨⟨(Quotient.functor (ChainDGCategory.zeroBoundaryRel Obj)).map
      (⟨(1 : K), closedDegZero_one Y.obj X.obj⟩ : Y ⟶ X),
    ((Quotient.functor (ChainDGCategory.zeroBoundaryRel Obj)).map_comp _ _).symm.trans
      ((CategoryTheory.Quotient.sound _ ⟨K.x, K.x_mem, K.d_x⟩).trans
        ((Quotient.functor (ChainDGCategory.zeroBoundaryRel Obj)).map_id _)),
    ((Quotient.functor (ChainDGCategory.zeroBoundaryRel Obj)).map_comp _ _).symm.trans
      ((CategoryTheory.Quotient.sound _ ⟨K.x, K.x_mem, K.d_x'⟩).trans
        ((Quotient.functor (ChainDGCategory.zeroBoundaryRel Obj)).map_id _))⟩⟩

theorem F_isHSplit : F.IsHSplit := fun _ _ => isIso_three _ _

end Sol

end GivenExample

end Given_0ba54afe
