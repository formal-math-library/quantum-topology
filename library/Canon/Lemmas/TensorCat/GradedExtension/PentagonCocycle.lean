/-
The scalars by which chosen associativity isomorphisms fail the pentagon form a 4-cocycle.
-/
import Canon.Lemmas.TensorCat.GradedExtension.CompositeFamily

/-!
# Pentagon scalars

Let `M g` be invertible bimodule categories indexed by a group, with presentations `t` of
`M (g h)` as the composite of `M g` and `M h` and associativity isomorphisms `a`.

* `TensorCat.BimodClass.IsPentagonScalar t a z`: the pentagon of `a` fails by `z`.
* `TensorCat.BimodClass.exists_isPentagonScalar`, `TensorCat.BimodClass.IsPentagonScalar.unique`:
  there is exactly one such `z`.
* `TensorCat.BimodClass.IsPentagonScalar.cocycle`: it is a 4-cocycle.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

namespace FinBimodCat

variable {M N Q : FinBimodCat k C C} (c : Composite M N Q)

/-- `m ⊠ -` commutes with scalar multiplication. -/
theorem Composite.map_smul_right (m : M.carrier) {n n' : N.carrier} (z : k) (f : n ⟶ n') :
    (c.functor.functor.obj m).map (z • f) = z • (c.functor.functor.obj m).map f := by
  obtain ⟨hm, hl, -⟩ := c.functor.isRightExactBilinear.1 m
  exact (c.functor.functor.obj m).map_smul z f

/-- `- ⊠ n` commutes with scalar multiplication. -/
theorem Composite.map_smul_left {m m' : M.carrier} (z : k) (f : m ⟶ m') (n : N.carrier) :
    (c.functor.functor.map (z • f)).app n = z • (c.functor.functor.map f).app n := by
  obtain ⟨hn, hl, -⟩ := c.functor.isRightExactBilinear.2 n
  exact (c.functor.functor.flip.obj n).map_smul z f

end FinBimodCat

namespace BimodClass

open FinBimodCat

variable {G : Type t} [Group G] {M : G → FinBimodCat k C C}

/-- The pentagon of the associativity isomorphisms `a` fails by `z`. -/
def IsPentagonScalar (t : ∀ {g h m : G}, g * h = m → Composite (M g) (M h) (M m))
    (a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m), AssocIso (t p) (t p') (t q) (t q'))
    (z : G → G → G → G → kˣ) : Prop :=
  ∀ {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl) (p₃ : l * n = ln)
    (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln) (p₇ : h * ln = hln)
    (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
    (u : (M g).carrier) (v : (M h).carrier) (r : (M l).carrier) (s : (M n).carrier),
    ((a p₄ p₃ p₈ p₉).iso (((t p₁).functor.functor.obj u).obj v) r s).hom ≫
        ((a p₁ p₇ p₉ p₁₀).iso u v (((t p₃).functor.functor.obj r).obj s)).hom =
      (z g h l n : k) •
        (((t p₈).functor.functor.map ((a p₁ p₂ p₄ p₅).iso u v r).hom).app s ≫
          ((a p₅ p₆ p₈ p₁₀).iso u (((t p₂).functor.functor.obj v).obj r) s).hom ≫
            ((t p₁₀).functor.functor.obj u).map ((a p₂ p₃ p₆ p₇).iso v r s).hom)

variable {t : ∀ {g h m : G}, g * h = m → Composite (M g) (M h) (M m)}
  {a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m), AssocIso (t p) (t p') (t q) (t q')}
  {z : G → G → G → G → kˣ}

/-- Associativity isomorphisms over invertible bimodule categories fail the pentagon by
scalars. -/
theorem exists_isPentagonScalar [IsAlgClosed k] [Simple (𝟙_ C.carrier)]
    (hM : ∀ g, (M g).IsInvertible) : ∃ z, IsPentagonScalar t a z := by
  have H : ∀ g h l n : G, ∃ z : kˣ, ∀ (u : (M g).carrier) (v : (M h).carrier)
      (r : (M l).carrier) (s : (M n).carrier),
      ((a (rfl : g * h * l = g * h * l) (rfl : l * n = l * n) rfl
            (mul_assoc (g * h) l n).symm).iso
          (((t (rfl : g * h = g * h)).functor.functor.obj u).obj v) r s).hom ≫
        ((a (rfl : g * h = g * h) (mul_assoc h l n).symm (mul_assoc (g * h) l n).symm
            (by simp only [mul_assoc] : g * (h * l * n) = g * h * l * n)).iso u v
          (((t (rfl : l * n = l * n)).functor.functor.obj r).obj s)).hom = _ := fun g h l n =>
    AssocIso.exists_pentagon_scalar (hM _) _ _
      (a (rfl : g * h = g * h) (rfl : h * l = h * l) rfl (mul_assoc g h l).symm)
      (a (mul_assoc g h l).symm rfl rfl _)
      (a rfl rfl rfl (mul_assoc h l n).symm)
  choose z hz using H
  refine ⟨z, fun {g h l n gh hl ln ghl hln m} p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s => ?_⟩
  subst p₁ p₂ p₃ p₄ p₆ p₈
  exact hz g h l n u v r s

/-- Some fourfold pure object is nonzero. -/
theorem exists_quad_not_isZero [Simple (𝟙_ C.carrier)] (hM : ∀ g, (M g).IsInvertible)
    {g h l n gh ghl m : G} (p₁ : g * h = gh) (p₄ : gh * l = ghl) (p₈ : ghl * n = m) :
    ∃ (u : (M g).carrier) (v : (M h).carrier) (r : (M l).carrier) (s : (M n).carrier),
      ¬ IsZero (((t p₈).functor.functor.obj (((t p₄).functor.functor.obj
        (((t p₁).functor.functor.obj u).obj v)).obj r)).obj s) := by
  obtain ⟨x, hx⟩ := (hM m).exists_not_isZero
  obtain ⟨q, s, π, hπ⟩ := (t p₈).exists_epi_pure x
  obtain ⟨q', r, π', hπ'⟩ := (t p₄).exists_epi_pure q
  obtain ⟨u, v, π'', hπ''⟩ := (t p₁).exists_epi_pure q'
  have h₁ := (t p₄).epi_map_app π'' r
  have h₂ := (t p₈).epi_map_app (((t p₄).functor.functor.map π'').app r ≫ π') s
  exact ⟨u, v, r, s, fun hz => hx (IsZero.of_epi
    (((t p₈).functor.functor.map (((t p₄).functor.functor.map π'').app r ≫ π')).app s ≫ π) hz)⟩

/-- An isomorphism from a nonzero object determines its scalar multiples. -/
theorem smul_iso_hom_injective {Q : FinBimodCat k C C} {x y : Q.carrier} (hx : ¬ IsZero x)
    (e : x ≅ y) {c d : k} (h : c • e.hom = d • e.hom) : c = d :=
  smul_left_injective k (fun h' : e.hom = 0 => hx ((IsZero.iff_id_eq_zero x).2
    (by rw [← e.hom_inv_id, h', zero_comp]))) h

/-- The pentagon scalar is unique. -/
theorem IsPentagonScalar.unique [Simple (𝟙_ C.carrier)] (hM : ∀ g, (M g).IsInvertible)
    (hz : IsPentagonScalar t a z) {z' : G → G → G → G → kˣ}
    (hz' : IsPentagonScalar t a z') : z = z' := by
  funext g h l n
  have p₅ : g * (h * l) = g * h * l := (mul_assoc g h l).symm
  have p₇ : h * (l * n) = h * l * n := (mul_assoc h l n).symm
  have p₉ : g * h * (l * n) = g * h * l * n := (mul_assoc (g * h) l n).symm
  have p₁₀ : g * (h * l * n) = g * h * l * n := by simp only [mul_assoc]
  obtain ⟨u, v, r, s, hne⟩ := exists_quad_not_isZero (t := t) hM (rfl : g * h = g * h)
    (rfl : g * h * l = g * h * l) (rfl : g * h * l * n = g * h * l * n)
  have e := (hz rfl rfl rfl rfl p₅ rfl p₇ rfl p₉ p₁₀ u v r s).symm.trans
    (hz' rfl rfl rfl rfl p₅ rfl p₇ rfl p₉ p₁₀ u v r s)
  exact Units.ext (smul_iso_hom_injective hne
    (((t rfl).functor.functor.mapIso ((a rfl rfl rfl p₅).iso u v r)).app s ≪≫
      (a p₅ rfl rfl p₁₀).iso u (((t rfl).functor.functor.obj v).obj r) s ≪≫
        ((t p₁₀).functor.functor.obj u).mapIso ((a rfl rfl rfl p₇).iso v r s)) e)

section Naturality

variable {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C} {cP : Composite M₁ M₂ M₁₂}
  {cX : Composite M₁₂ M₃ X} {cQ : Composite M₂ M₃ M₂₃} {cY : Composite M₁ M₂₃ X}
  (e : AssocIso cP cX cQ cY)

@[reassoc]
theorem AssocIso.naturality₁ {m m' : M₁.carrier} (f : m ⟶ m') (n : M₂.carrier)
    (x : M₃.carrier) :
    (cX.functor.functor.map ((cP.functor.functor.map f).app n)).app x ≫ (e.iso m' n x).hom =
      (e.iso m n x).hom ≫ (cY.functor.functor.map f).app ((cQ.functor.functor.obj n).obj x) := by
  simpa using e.iso_naturality f (𝟙 n) (𝟙 x)

@[reassoc]
theorem AssocIso.naturality₂ (m : M₁.carrier) {n n' : M₂.carrier} (g : n ⟶ n')
    (x : M₃.carrier) :
    (cX.functor.functor.map ((cP.functor.functor.obj m).map g)).app x ≫ (e.iso m n' x).hom =
      (e.iso m n x).hom ≫ (cY.functor.functor.obj m).map ((cQ.functor.functor.map g).app x) := by
  simpa using e.iso_naturality (𝟙 m) g (𝟙 x)

@[reassoc]
theorem AssocIso.naturality₃ (m : M₁.carrier) (n : M₂.carrier) {x x' : M₃.carrier}
    (h : x ⟶ x') :
    (cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).map h ≫ (e.iso m n x').hom =
      (e.iso m n x).hom ≫ (cY.functor.functor.obj m).map ((cQ.functor.functor.obj n).map h) := by
  simpa using e.iso_naturality (𝟙 m) (𝟙 n) h

end Naturality

/-- The pentagon scalars satisfy the cocycle identity. -/
theorem IsPentagonScalar.cocycle [Simple (𝟙_ C.carrier)] (hM : ∀ g, (M g).IsInvertible)
    (hz : IsPentagonScalar t a z) (g h l n o : G) :
    z (g * h) l n o * z g h (l * n) o * z g h l n =
      z h l n o * z g (h * l) n o * z g h l (n * o) := by
  obtain ⟨gh, e₁⟩ : ∃ x, g * h = x := ⟨_, rfl⟩
  obtain ⟨hl, e₂⟩ : ∃ x, h * l = x := ⟨_, rfl⟩
  obtain ⟨ln, e₃⟩ : ∃ x, l * n = x := ⟨_, rfl⟩
  obtain ⟨no, e₄⟩ : ∃ x, n * o = x := ⟨_, rfl⟩
  obtain ⟨ghl, f₁⟩ : ∃ x, gh * l = x := ⟨_, rfl⟩
  obtain ⟨hln, f₂⟩ : ∃ x, hl * n = x := ⟨_, rfl⟩
  obtain ⟨lno, f₃⟩ : ∃ x, ln * o = x := ⟨_, rfl⟩
  obtain ⟨ghln, d₁⟩ : ∃ x, ghl * n = x := ⟨_, rfl⟩
  obtain ⟨hlno, d₂⟩ : ∃ x, hln * o = x := ⟨_, rfl⟩
  obtain ⟨m, q⟩ : ∃ x, ghln * o = x := ⟨_, rfl⟩
  have f₁' : g * hl = ghl := by simp only [← e₁, ← e₂, ← f₁, mul_assoc]
  have f₂' : h * ln = hln := by simp only [← e₂, ← e₃, ← f₂, mul_assoc]
  have f₃' : l * no = lno := by simp only [← e₃, ← e₄, ← f₃, mul_assoc]
  have d₁' : g * hln = ghln := by simp only [← e₁, ← e₂, ← f₁, ← f₂, ← d₁, mul_assoc]
  have d₁'' : gh * ln = ghln := by simp only [← e₁, ← e₃, ← f₁, ← d₁, mul_assoc]
  have d₂' : h * lno = hlno := by simp only [← e₂, ← e₃, ← f₂, ← f₃, ← d₂, mul_assoc]
  have d₂'' : hl * no = hlno := by simp only [← e₂, ← e₄, ← f₂, ← d₂, mul_assoc]
  have q₁ : ghl * no = m := by simp only [← e₄, ← d₁, ← q, mul_assoc]
  have q₂ : gh * lno = m := by simp only [← e₁, ← e₃, ← f₁, ← f₃, ← d₁, ← q, mul_assoc]
  have q₃ : g * hlno = m := by
    simp only [← e₁, ← e₂, ← f₁, ← f₂, ← d₁, ← d₂, ← q, mul_assoc]
  rw [e₁, e₂, e₃, e₄]
  obtain ⟨x, hx⟩ := (hM m).exists_not_isZero
  obtain ⟨xq, E, π, hπ⟩ := (t q).exists_epi_pure x
  obtain ⟨xf, D, π₁, hπ₁⟩ := (t d₁).exists_epi_pure xq
  obtain ⟨xe, C', π₂, hπ₂⟩ := (t f₁).exists_epi_pure xf
  obtain ⟨A, B, π₃, hπ₃⟩ := (t e₁).exists_epi_pure xe
  have hne : ¬ IsZero (((t q).functor.functor.obj (((t d₁).functor.functor.obj
      (((t f₁).functor.functor.obj (((t e₁).functor.functor.obj A).obj B)).obj C')).obj
        D)).obj E) := by
    have := (t f₁).epi_map_app π₃ C'
    have := (t d₁).epi_map_app (((t f₁).functor.functor.map π₃).app C' ≫ π₂) D
    have := (t q).epi_map_app
      (((t d₁).functor.functor.map (((t f₁).functor.functor.map π₃).app C' ≫ π₂)).app D ≫ π₁) E
    exact fun hz => hx (IsZero.of_epi (((t q).functor.functor.map
      (((t d₁).functor.functor.map (((t f₁).functor.functor.map π₃).app C' ≫ π₂)).app D ≫
        π₁)).app E ≫ π) hz)
  let AB := ((t e₁).functor.functor.obj A).obj B
  let BC := ((t e₂).functor.functor.obj B).obj C'
  let CD := ((t e₃).functor.functor.obj C').obj D
  let DE := ((t e₄).functor.functor.obj D).obj E
  let iA := (a e₁ e₂ f₁ f₁').iso A B C'
  let iB := (a f₁' f₂ d₁ d₁').iso A BC D
  let iC := (a d₁' d₂ q q₃).iso A (((t f₂).functor.functor.obj BC).obj D) E
  let iD := (a e₂ e₃ f₂ f₂').iso B C' D
  let iE := (a f₂' f₃ d₂ d₂').iso B CD E
  let iF := (a e₃ e₄ f₃ f₃').iso C' D E
  let R := ((t q).functor.functor.mapIso (((t d₁).functor.functor.mapIso iA).app D)).app E ≪≫
    ((t q).functor.functor.mapIso iB).app E ≪≫ iC ≪≫
      ((t q₃).functor.functor.obj A).mapIso (((t d₂).functor.functor.mapIso iD).app E) ≪≫
        ((t q₃).functor.functor.obj A).mapIso iE ≪≫
          ((t q₃).functor.functor.obj A).mapIso (((t d₂').functor.functor.obj B).mapIso iF)
  let TOP := ((a d₁ e₄ q q₁).iso (((t f₁).functor.functor.obj AB).obj C') D E).hom ≫
    ((a f₁ f₃' q₁ q₂).iso AB C' DE).hom ≫
      ((a e₁ d₂' q₂ q₃).iso A B (((t f₃').functor.functor.obj C').obj DE)).hom
  have h₁ : TOP = ((z gh l n o * z g h ln o * z g h l n : kˣ) : k) • R.hom := by
    have r₁ := hz f₁ e₃ e₄ d₁ d₁'' f₃ f₃' q q₁ q₂ AB C' D E
    have r₂ := hz e₁ f₂' f₃ d₁'' d₁' d₂ d₂' q q₂ q₃ A B CD E
    have r₃ := congrArg (fun f => ((t q).functor.functor.map f).app E)
      (hz e₁ e₂ e₃ f₁ f₁' f₂ f₂' d₁ d₁'' d₁' A B C' D)
    simp only [Functor.map_comp, NatTrans.comp_app, Composite.map_smul_left] at r₃
    simp only [TOP]
    rw [reassoc_of% r₁]
    simp only [Linear.smul_comp, Category.assoc]
    rw [AssocIso.naturality₃, reassoc_of% r₂]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    rw [reassoc_of% r₃]
    simp only [Linear.smul_comp, Category.assoc, smul_smul, AB, BC, CD,
      R, iA, iB, iC, iD, iE, iF, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      AssocIso.naturality₂_assoc, Units.val_mul, mul_assoc]
  have h₂ : TOP = ((z h l n o * z g hl n o * z g h l no : kˣ) : k) • R.hom := by
    have r₁ := hz e₁ e₂ f₃' f₁ f₁' d₂'' d₂' q₁ q₂ q₃ A B C' DE
    have r₂ := hz f₁' f₂ e₄ d₁ d₁' d₂ d₂'' q q₁ q₃ A BC D E
    have r₃ := congrArg ((t q₃).functor.functor.obj A).map
      (hz e₂ e₃ e₄ f₂ f₂' f₃ f₃' d₂ d₂'' d₂' B C' D E)
    simp only [Functor.map_comp, Composite.map_smul_right] at r₃
    simp only [TOP]
    rw [r₁]
    simp only [Linear.comp_smul]
    rw [← AssocIso.naturality₁_assoc, reassoc_of% r₂]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    rw [r₃]
    simp only [Linear.comp_smul, smul_smul, BC, DE,
      R, iA, iB, iC, iD, iE, iF, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      Units.val_mul]
    congr 1
    ring
  exact Units.ext (smul_iso_hom_injective hne R (h₁.symm.trans h₂))

end BimodClass

end TensorCat

end
